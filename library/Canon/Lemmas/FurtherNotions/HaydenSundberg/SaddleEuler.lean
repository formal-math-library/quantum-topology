/-
The Euler characteristic of a saddle.
-/
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Canon.Lemmas.FurtherNotions.HaydenSundberg.SaddleWindow
import Canon.Lemmas.FurtherNotions.HaydenSundberg.Strip

/-!
# A saddle has Euler characteristic minus one

At one end of a saddle the curve runs through the window.  Off the middle of the window the saddle
is like the cylinder over that end, which has Euler characteristic `0`.  Over the window the
cylinder consists of two discs, and the saddle is contractible.

## Main results

* `FurtherNotions.HaydenSundberg.eulerCharacteristic_of_isSaddleStep`.
-/

open AlgebraicTopology Diagram Knot Set Topology
open scoped Manifold

noncomputable section

namespace FurtherNotions.HaydenSundberg

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}
  {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {h τ s : ℝ} {γ : ℝ → ℝ → ℝ}
  {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A point lies over the window if its coordinates lie in the square. -/
theorem mem_vertCylinder_iff {z : EuclideanSpace ℝ (Fin 3) × ℝ} :
    z.1 ∈ vertCylinder (e '' unitSquare) ↔ coord e z ∈ unitSquare :=
  ⟨fun ⟨w, hw, h⟩ => by rwa [coord, ← h, e.symm_apply_apply],
    fun h => ⟨_, h, e.apply_symm_apply _⟩⟩

namespace IsSaddleAt

/-- The surface of a saddle has this form. -/
theorem isStrip (hs : IsSaddleAt E e h τ γ) : IsStrip E.surface e h F.link.carrier γ where
  slab _ hz := hz.2
  outside z ht hz := (and_iff_left ht).trans (hs.2.2.1 _ ht _ (mem_vertCylinder_iff.not.2 hz))
  inside z ht hz := by
    refine (and_iff_left ht).trans ((hs.2.2.2.1 _ ht _ (mem_vertCylinder_iff.2 hz)).trans
      (and_congr_right fun _ => ⟨?_, fun h => ⟨_, e.apply_symm_apply _, h⟩⟩))
    rintro ⟨w, hw, h⟩
    rwa [coord, ← hw, e.symm_apply_apply]
  lt_one q hq t ht := hs.2.2.2.2.1 t ht q (abs_le.1 hq)

/-- So has the cylinder over one of its levels. -/
theorem isStrip_cylinder (hs : IsSaddleAt E e h τ γ) (hs0 : s ∈ Icc (0 : ℝ) 1)
    (hL : ∀ x, (x, s) ∈ E.carrier ↔ x ∈ L.carrier) :
    IsStrip (LinkCobordism.cylinder L).surface e h F.link.carrier fun q _ => γ q s := by
  have hz : ∀ z : EuclideanSpace ℝ (Fin 3) × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      (z ∈ (LinkCobordism.cylinder L).surface ↔ (z.1, s) ∈ E.surface) := fun z ht =>
    (and_iff_left ht).trans ((hL z.1).symm.trans (and_iff_left hs0).symm)
  exact ⟨fun z h => h.2, fun z ht hw => (hz z ht).trans (hs.isStrip.outside (z.1, s) hs0 hw),
    fun z ht hw => (hz z ht).trans (hs.isStrip.inside (z.1, s) hs0 hw),
    fun q hq _ _ => hs.isStrip.lt_one q hq s hs0⟩

/-- At every time the curve runs through the window, perhaps with double points, or it is cut. -/
theorem nonneg_or_isCutProfile (hs : IsSaddleAt E e h τ γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ q ∈ Icc (-1 : ℝ) 1, 0 ≤ γ q t) ∨ IsCutProfile fun q => γ q t := by
  have hτ : ∀ q ∈ Icc (-1 : ℝ) 1, 0 ≤ γ q τ := fun q hq => by
    have hcl : IsClosed {t | (q, t) ∈ saddleBase fun y => γ y.1 y.2} :=
      (isCompact_saddleBase hs.isCompact_saddlePiece).isClosed.preimage
        (continuous_const.prodMk continuous_id)
    suffices h : τ ∈ {t | (q, t) ∈ saddleBase fun y => γ y.1 y.2} from h.2
    obtain ⟨h0, h1, -, -, -, hp | hp⟩ := hs
    · refine hcl.closure_subset_iff.2 (show Ico 0 τ ⊆ _ from fun t ht => ?_)
        (by rw [closure_Ico h0.ne]; exact ⟨h0.le, le_rfl⟩)
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans h1.le⟩
      exact ⟨⟨hq, ht'⟩, ((hp t ht').1 ht.2 q hq).le⟩
    · refine hcl.closure_subset_iff.2 (show Ioc τ 1 ⊆ _ from fun t ht => ?_)
        (by rw [closure_Ioc h1.ne]; exact ⟨le_rfl, h1.le⟩)
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le.trans ht.1.le, ht.2⟩
      exact ⟨⟨hq, ht'⟩, ((hp t ht').2 ht.1 q hq).le⟩
  obtain ⟨-, -, -, -, -, hp⟩ := hs
  rcases lt_trichotomy t τ with h' | rfl | h' <;> rcases hp with hp | hp
  · exact .inl fun q hq => ((hp t ht).1 h' q hq).le
  · exact .inr ((hp t ht).1 h')
  · exact .inl hτ
  · exact .inl hτ
  · exact .inr ((hp t ht).2 h')
  · exact .inl fun q hq => ((hp t ht).2 h' q hq).le

/-- Near the lower and the upper side of the window the profile is positive at all times. -/
theorem exists_isRimProfile (hs : IsSaddleAt E e h τ γ) :
    ∃ c, 0 ≤ c ∧ c < 1 ∧ IsRimProfile c γ := by
  have hD := isCompact_saddleBase hs.isCompact_saddlePiece
  have hγ := continuousOn_saddleBase hs.isCompact_saddlePiece
  let Z : Set (ℝ × ℝ) := saddleBase (fun y => γ y.1 y.2) ∩ (fun y => γ y.1 y.2) ⁻¹' {0}
  have hZ : IsCompact Z := hD.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed hD.isClosed isClosed_singleton) inter_subset_left
  obtain ⟨y, hy, hmax⟩ := (hZ.insert ((0 : ℝ), (0 : ℝ))).exists_isMaxOn (insert_nonempty _ _)
    (f := fun y : ℝ × ℝ => |y.1|) (by fun_prop)
  have hZ0 : ∀ q ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ q t = 0 → |q| ≤ |y.1| :=
    fun q hq t ht h0 => isMaxOn_iff.1 hmax (q, t) (.inr ⟨⟨⟨hq, ht⟩, h0.ge⟩, h0⟩)
  have hpos : ∀ q, |y.1| < |q| → |q| ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, 0 < γ q t := fun q hc hq t ht => by
    have hq := abs_le.1 hq
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun h0 => (hZ0 q hq t ht h0.symm).not_gt hc
    rcases hs.nonneg_or_isCutProfile ht with hp | ⟨q₁, q₂, h1, h12, h2, hp⟩
    · exact (hp q hq).not_gt hlt
    · obtain ⟨h3, h4⟩ := (hp q hq).1.1 hlt
      have i1 : q₁ ∈ Icc (-1 : ℝ) 1 := ⟨h1.le, (h12.trans h2).le⟩
      have i2 : q₂ ∈ Icc (-1 : ℝ) 1 := ⟨(h1.trans h12).le, h2.le⟩
      have j1 := abs_le.1 (hZ0 q₁ i1 t ht ((hp q₁ i1).2.2 (.inl rfl)))
      have j2 := abs_le.1 (hZ0 q₂ i2 t ht ((hp q₂ i2).2.2 (.inr rfl)))
      exact hc.not_ge (abs_le.2 ⟨j1.1.trans h3.le, h4.le.trans j2.2⟩)
  refine ⟨|y.1|, abs_nonneg _, ?_, hpos,
    hγ.mono fun z hz => ⟨⟨abs_le.1 hz.1.2, hz.2⟩, (hpos _ hz.1.1 hz.1.2 _ hz.2).le⟩⟩
  rcases hy with rfl | ⟨⟨⟨hq, ht⟩, -⟩, h0⟩
  · simp
  · refine (abs_le.2 hq).lt_of_ne fun h1 => ?_
    have hδ := eq_or_eq_neg_of_abs_eq h1
    exact (hs.side_pos hδ).ne' ((hs.side_eq hδ ht).symm.trans h0)

/-- The saddle is compared with the cylinder over an end at which the curve runs through. -/
theorem eulerCharacteristic_of_through (hs : IsSaddleAt E e h τ γ) (hs0 : s ∈ Icc (0 : ℝ) 1)
    (hL : ∀ x, (x, s) ∈ E.carrier ↔ x ∈ L.carrier) (hp : IsThroughProfile fun q => γ q s) :
    eulerCharacteristic E.surface = -1 := by
  obtain ⟨c, hc0, hc1, hγ⟩ := hs.exists_isRimProfile
  have hE := hs.isStrip
  have hC := hs.isStrip_cylinder hs0 hL
  have hg : IsRimProfile c fun q _ => γ q s := ⟨fun q hc hq _ _ => hγ.pos q hc hq s hs0,
    hγ.continuousOn.comp (f := fun y : ℝ × ℝ => (y.1, s)) (by fun_prop) fun y hy => ⟨hy.1, hs0⟩⟩
  have hside : ∀ q, |q| = 1 → ∀ t ∈ Icc (0 : ℝ) 1, γ q t = γ q s := fun q hq t ht =>
    (hs.side_eq (eq_or_eq_neg_of_abs_eq hq) ht).trans
      (hs.side_eq (eq_or_eq_neg_of_abs_eq hq) hs0).symm
  obtain ⟨N₀, hN₀⟩ := E.exists_isHomologyFinite_surface
  obtain ⟨N₁, hN₁⟩ := (LinkCobordism.cylinder L).exists_isHomologyFinite_surface
  obtain ⟨N₂, hN₂, h2⟩ := hC.exists_isHomologyFinite_sheets (J := fun _ : Unit => univ)
    (fun _ => isOpen_univ) (fun _ => convex_univ) (fun _ => ⟨0, trivial, by simp⟩)
    (fun i j hij => (hij rfl).elim) (fun _ q hq _ _ => hp q hq.2)
    (fun _ => (continuousOn_saddleBase hs.isCompact_saddlePiece).comp
      (f := fun y : ℝ × ℝ => (y.1, s)) (by fun_prop)
        fun y hy => ⟨⟨hy.1.2, hs0⟩, (hp _ hy.1.2).le⟩)
  rw [show {z ∈ (LinkCobordism.cylinder L).surface | coord e z ∈ unitSquare ∧
      ∃ _ : Unit, coord e z 1 ∈ univ} =
      (LinkCobordism.cylinder L).surface ∩ {z | coord e z ∈ unitSquare} by ext z; simp] at hN₂ h2
  have hW : ContractibleSpace ↥(E.surface ∩ {z | coord e z ∈ unitSquare}) := by
    rw [show E.surface ∩ {z | coord e z ∈ unitSquare} =
      E.surface ∩ {p | p.1 ∈ vertCylinder (e '' unitSquare)} by
        ext z; exact and_congr_right fun _ => mem_vertCylinder_iff.symm]
    exact hs.contractibleSpace_window
  have k1 := hE.eulerCharacteristic_eq hc0 hc1 hγ (hN₀.mono (le_max_left N₀ 1))
    (isHomologyFinite_of_contractibleSpace.mono (le_max_right N₀ 1))
  have k2 := hC.eulerCharacteristic_eq hc0 hc1 hg
    (hN₁.mono (le_max_left N₁ N₂)) (hN₂.mono (le_max_right N₁ N₂))
  rw [(LinkCobordism.cylinder L).eulerCharacteristic_of_traced (fun _ => L)
      (fun i => (L.contDiff i).comp contDiff_snd) fun t _ x => Iff.rfl, h2, Fintype.card_unit] at k2
  rw [BordismB.eulerCharacteristic_eq_one_of_contractibleSpace
      ↥(E.surface ∩ {z | coord e z ∈ unitSquare}),
    eulerCharacteristic_eq_of_homeomorph (hE.rimHomeomorph hC hγ hg hside)] at k1
  omega

end IsSaddleAt

/-- **A saddle has Euler characteristic `-1`.** -/
theorem eulerCharacteristic_of_isSaddleStep {m : MovieStep X Y} (hs : IsSaddleStep F G E m) :
    eulerCharacteristic E.surface = -1 := by
  obtain ⟨e, h, τ, γ, hs⟩ := exists_isSaddleAt hs
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain hp | hp := hs.2.2.2.2.2
  · exact hs.eulerCharacteristic_of_through h0 (fun x => by
      obtain ⟨ε, hε, hb⟩ := E.bottom'
      exact (hb 0 hε).1 x) ((hp 0 h0).1 hs.1)
  · exact hs.eulerCharacteristic_of_through h1 (fun x => by
      obtain ⟨ε, hε, ht⟩ := E.top'
      exact (ht 1 (by linarith)).1 x) ((hp 1 h1).2 hs.2.1)

end FurtherNotions.HaydenSundberg

end
