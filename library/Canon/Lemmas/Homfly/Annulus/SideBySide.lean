/-
Loops of configurations placed side by side: the stack of two closed braids.
-/
import Canon.Lemmas.Homfly.Annulus.CrossingTriple
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.Homfly.Annulus.StackIsotopy

/-!
# The stack of two closed braids

Moving the radii `r` of a loop of configurations to `2 r + 1` puts it into the outer half of the
annulus, moving them to `r / (r + 2)` into the inner half.  Two loops moved in this way form one
loop, which reads the words of the two loops one after the other when they are read at different
angles.  So the stack of two closed braids is the closed braid of the two braids side by side.

## Main definitions

* `Homfly.AnnulusLoop.sideR`, `Homfly.AnnulusLoop.sideZ`: two loops side by side.

## Main results

* `Homfly.AnnulusLoop.readsOn_side_left`, `Homfly.AnnulusLoop.readsOn_side_right`.
* `Homfly.AnnulusLoop.exists_stack_closure`: the stack of two closed braids.
-/

noncomputable section

namespace Homfly

namespace AnnulusLoop

open Set Braid Braid.ClosedBraid Annulus
open scoped ContDiff

variable {m n : ℕ}

/-! ### Loops side by side -/

/-- The radii of two loops side by side, the first one outside. -/
def sideR (r₁ : Fin m → ℝ → ℝ) (r₂ : Fin n → ℝ → ℝ) : Fin (m + n) → ℝ → ℝ :=
  Fin.append (fun a θ => 2 * r₁ a θ + 1) (fun c θ => r₂ c θ / (r₂ c θ + 2))

/-- The heights of two loops side by side. -/
def sideZ (z₁ : Fin m → ℝ → ℝ) (z₂ : Fin n → ℝ → ℝ) : Fin (m + n) → ℝ → ℝ :=
  Fin.append z₁ z₂

/-- Numberings of the strands of two loops give one of the strands of both. -/
def sideEquiv (e₁ : Fin m ≃ Fin m) (e₂ : Fin n ≃ Fin n) : Fin (m + n) ≃ Fin (m + n) :=
  (finSumFinEquiv.symm.trans (e₁.sumCongr e₂)).trans finSumFinEquiv

/-- The numbering of both loops on the strands of the first. -/
theorem sideEquiv_castAdd (e₁ : Fin m ≃ Fin m) (e₂ : Fin n ≃ Fin n) (a : Fin m) :
    sideEquiv e₁ e₂ (Fin.castAdd n a) = Fin.castAdd n (e₁ a) := by
  simp [sideEquiv]

/-- The numbering of both loops on the strands of the second. -/
theorem sideEquiv_natAdd (e₁ : Fin m ≃ Fin m) (e₂ : Fin n ≃ Fin n) (c : Fin n) :
    sideEquiv e₁ e₂ (Fin.natAdd m c) = Fin.natAdd m (e₂ c) := by
  simp [sideEquiv]

/-- A letter of the first word exchanges the slots of the first loop. -/
theorem sideEquiv_trans_left (e₁ : Fin m ≃ Fin m) (e₂ : Fin n ≃ Fin n) (l : Fin (m - 1) × Bool) :
    (sideEquiv e₁ e₂).trans (slotSwap (N := m + n)
        (shiftLetter 0 (show 0 + m ≤ m + n by omega) l).1) =
      sideEquiv (e₁.trans (slotSwap l.1)) e₂ := by
  ext k : 1
  refine Fin.addCases (fun a => ?_) (fun c => ?_) k
  · simp only [Equiv.trans_apply, sideEquiv_castAdd, slotSwap_eq_adjSwap]
    apply Fin.ext
    simp only [Fin.val_castAdd, adjSwap_val, shiftLetter]
    split_ifs <;> omega
  · simp only [Equiv.trans_apply, sideEquiv_natAdd, slotSwap_eq_adjSwap]
    apply Fin.ext
    simp only [Fin.val_natAdd, adjSwap_val, shiftLetter]
    have := l.1.isLt
    split_ifs <;> omega

/-- A letter of the second word exchanges the slots of the second loop. -/
theorem sideEquiv_trans_right (e₁ : Fin m ≃ Fin m) (e₂ : Fin n ≃ Fin n)
    (l : Fin (n - 1) × Bool) :
    (sideEquiv e₁ e₂).trans (slotSwap (N := m + n) (shiftLetter m le_rfl l).1) =
      sideEquiv e₁ (e₂.trans (slotSwap l.1)) := by
  ext k : 1
  refine Fin.addCases (fun a => ?_) (fun c => ?_) k
  · simp only [Equiv.trans_apply, sideEquiv_castAdd, slotSwap_eq_adjSwap]
    apply Fin.ext
    simp only [Fin.val_castAdd, adjSwap_val, shiftLetter]
    have := (e₁ a).isLt
    split_ifs <;> omega
  · simp only [Equiv.trans_apply, sideEquiv_natAdd, slotSwap_eq_adjSwap]
    apply Fin.ext
    simp only [Fin.val_natAdd, adjSwap_val, shiftLetter]
    split_ifs <;> omega

variable {r₁ z₁ : Fin m → ℝ → ℝ} {r₂ z₂ : Fin n → ℝ → ℝ} {σ₁ : Equiv.Perm (Fin m)}
  {σ₂ : Equiv.Perm (Fin n)}

/-- The inner loop stays inside the outer one. -/
theorem side_radius_lt (h₁ : IsConfLoop σ₁ r₁ z₁) (h₂ : IsConfLoop σ₂ r₂ z₂) (a : Fin m)
    (c : Fin n) (θ : ℝ) :
    sideR r₁ r₂ (Fin.natAdd m c) θ < sideR r₁ r₂ (Fin.castAdd n a) θ := by
  simp only [sideR, Fin.append_left, Fin.append_right]
  have h1 := h₁.pos a θ
  have h2 := h₂.pos c θ
  calc r₂ c θ / (r₂ c θ + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    _ < 2 * r₁ a θ + 1 := by linarith

/-- Moving into the inner half keeps the order of the radii. -/
theorem inner_lt_inner {s t : ℝ} (hs : 0 < s) (h : s < t) : s / (s + 2) < t / (t + 2) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Two loops side by side form a loop. -/
theorem isConfLoop_side (h₁ : IsConfLoop σ₁ r₁ z₁) (h₂ : IsConfLoop σ₂ r₂ z₂) :
    IsConfLoop (sideEquiv σ₁ σ₂) (sideR r₁ r₂) (sideZ z₁ z₂) where
  contDiff_r k := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · simpa only [sideR, Fin.append_left] using
        (contDiff_const.mul (h₁.contDiff_r a)).add contDiff_const
    · have hne : ∀ θ, r₂ c θ + 2 ≠ 0 := fun θ => by linarith [h₂.pos c θ]
      simp only [sideR, Fin.append_right]
      exact (h₂.contDiff_r c).div ((h₂.contDiff_r c).add contDiff_const) hne
  contDiff_z k := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · simpa only [sideZ, Fin.append_left] using h₁.contDiff_z a
    · simpa only [sideZ, Fin.append_right] using h₂.contDiff_z c
  pos k θ := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · simp only [sideR, Fin.append_left]
      linarith [h₁.pos a θ]
    · simp only [sideR, Fin.append_right]
      exact div_pos (h₂.pos c θ) (by linarith [h₂.pos c θ])
  inj θ k l := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      refine Fin.addCases (fun a' => ?_) (fun c' => ?_) l <;> intro hr hz
    · simp only [sideR, sideZ, Fin.append_left] at hr hz
      rw [h₁.inj θ a a' (by linarith) hz]
    · exact absurd hr.symm (side_radius_lt h₁ h₂ a c' θ).ne
    · exact absurd hr (side_radius_lt h₁ h₂ a' c θ).ne
    · simp only [sideR, sideZ, Fin.append_right] at hr hz
      have he : r₂ c θ = r₂ c' θ := by
        rcases lt_trichotomy (r₂ c θ) (r₂ c' θ) with h | h | h
        · exact absurd hr (inner_lt_inner (h₂.pos _ _) h).ne
        · exact h
        · exact absurd hr.symm (inner_lt_inner (h₂.pos _ _) h).ne
      rw [h₂.inj θ c c' he hz]
  shift_r k θ := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      simp [sideR, sideEquiv_castAdd, sideEquiv_natAdd, h₁.shift_r, h₂.shift_r]
  shift_z k θ := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      simp [sideZ, sideEquiv_castAdd, sideEquiv_natAdd, h₁.shift_z, h₂.shift_z]

/-- Two loops that stay in their slots stay in their slots side by side. -/
theorem idleOn_side (h₁ : IsConfLoop σ₁ r₁ z₁) (h₂ : IsConfLoop σ₂ r₂ z₂) {e₁ : Fin m ≃ Fin m}
    {e₂ : Fin n ≃ Fin n} {α β : ℝ} (i₁ : IdleOn r₁ e₁ α β) (i₂ : IdleOn r₂ e₂ α β) :
    IdleOn (sideR r₁ r₂) (sideEquiv e₁ e₂) α β := by
  intro θ hθ k l
  refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
    refine Fin.addCases (fun a' => ?_) (fun c' => ?_) l <;>
      simp only [sideEquiv_castAdd, sideEquiv_natAdd] <;> intro hlt
  · have := i₁ θ hθ a a' hlt
    simp only [sideR, Fin.append_left]
    linarith
  · exact side_radius_lt h₁ h₂ a c' θ
  · rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hlt
    have := (e₁ a').isLt
    omega
  · have hlt' : e₂ c < e₂ c' := Fin.lt_def.2 (by
      rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt
      omega)
    simp only [sideR, Fin.append_right]
    exact inner_lt_inner (h₂.pos _ _) (i₂ θ hθ c c' hlt')

/-- Side by side with a loop that stays in its slots, the first loop reads its word. -/
theorem readsOn_side_left (h₁ : IsConfLoop σ₁ r₁ z₁) (h₂ : IsConfLoop σ₂ r₂ z₂)
    {e₂ : Fin n ≃ Fin n} :
    ∀ {u : List (Fin (m - 1) × Bool)} {e₁ : Fin m ≃ Fin m} {α β : ℝ},
      ReadsOn r₁ z₁ u e₁ α β → IdleOn r₂ e₂ α β →
      ReadsOn (sideR r₁ r₂) (sideZ z₁ z₂)
        (u.map (shiftLetter 0 (show 0 + m ≤ m + n by omega))) (sideEquiv e₁ e₂) α β
  | [], _, _, _, h, hi => ⟨h.1, idleOn_side h₁ h₂ h.2 hi⟩
  | l :: u, e₁, α, β, ⟨t, s, h1, h2, h3, h4, h5, h6⟩, hi => by
    have hts := h2.le
    have hrest := h6.lt.le
    have ih := readsOn_side_left h₁ h₂ h6 (hi.mono (h1.le.trans hts) le_rfl)
    rw [← sideEquiv_trans_left] at ih
    refine ⟨t, s, h1, h2, h3, idleOn_side h₁ h₂ h4 (hi.mono le_rfl (hts.trans hrest)),
      fun θ hθ => ?_, ih⟩
    have hθ' : θ ∈ Icc α β := ⟨h1.le.trans hθ.1, hθ.2.trans hrest⟩
    refine ⟨fun k k' => ?_, fun k k' => ?_⟩
    · refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
        refine Fin.addCases (fun a' => ?_) (fun c' => ?_) k' <;>
          simp only [sideEquiv_castAdd, sideEquiv_natAdd] <;> intro hlt hn
      · simp only [Fin.val_castAdd, shiftLetter, zero_add] at hn
        have := (h5 θ hθ).1 a a' hlt hn
        simp only [sideR, Fin.append_left]
        linarith
      · exact side_radius_lt h₁ h₂ a c' θ
      · rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hlt
        have := (e₁ a').isLt
        omega
      · have hlt' : e₂ c < e₂ c' := Fin.lt_def.2 (by
          rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt
          omega)
        simp only [sideR, Fin.append_right]
        exact inner_lt_inner (h₂.pos _ _) (hi θ hθ' c c' hlt')
    · have := l.1.isLt
      refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
        refine Fin.addCases (fun a' => ?_) (fun c' => ?_) k' <;>
          simp only [sideEquiv_castAdd, sideEquiv_natAdd, Fin.val_castAdd, Fin.val_natAdd,
            shiftLetter, zero_add] <;> intro ha hb
      · simpa only [sideZ, Fin.append_left] using (h5 θ hθ).2 a a' ha hb
      all_goals omega

/-- Side by side with a loop that stays in its slots, the second loop reads its word. -/
theorem readsOn_side_right (h₁ : IsConfLoop σ₁ r₁ z₁) (h₂ : IsConfLoop σ₂ r₂ z₂)
    {e₁ : Fin m ≃ Fin m} :
    ∀ {w : List (Fin (n - 1) × Bool)} {e₂ : Fin n ≃ Fin n} {α β : ℝ},
      ReadsOn r₂ z₂ w e₂ α β → IdleOn r₁ e₁ α β →
      ReadsOn (sideR r₁ r₂) (sideZ z₁ z₂)
        (w.map (shiftLetter m (le_refl (m + n)))) (sideEquiv e₁ e₂) α β
  | [], _, _, _, h, hi => ⟨h.1, idleOn_side h₁ h₂ hi h.2⟩
  | l :: w, e₂, α, β, ⟨t, s, h1, h2, h3, h4, h5, h6⟩, hi => by
    have hts := h2.le
    have hrest := h6.lt.le
    have ih := readsOn_side_right h₁ h₂ h6 (hi.mono (h1.le.trans hts) le_rfl)
    rw [← sideEquiv_trans_right] at ih
    refine ⟨t, s, h1, h2, h3, idleOn_side h₁ h₂ (hi.mono le_rfl (hts.trans hrest)) h4,
      fun θ hθ => ?_, ih⟩
    have hθ' : θ ∈ Icc α β := ⟨h1.le.trans hθ.1, hθ.2.trans hrest⟩
    refine ⟨fun k k' => ?_, fun k k' => ?_⟩
    · refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
        refine Fin.addCases (fun a' => ?_) (fun c' => ?_) k' <;>
          simp only [sideEquiv_castAdd, sideEquiv_natAdd] <;> intro hlt hn
      · have := hi θ hθ' a a' hlt
        simp only [sideR, Fin.append_left]
        linarith
      · exact side_radius_lt h₁ h₂ a c' θ
      · rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hlt
        have := (e₁ a').isLt
        omega
      · have hlt' : e₂ c < e₂ c' := Fin.lt_def.2 (by
          rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt
          omega)
        simp only [Fin.val_natAdd, shiftLetter] at hn
        simp only [sideR, Fin.append_right]
        exact inner_lt_inner (h₂.pos _ _) ((h5 θ hθ).1 c c' hlt' (by omega))
    · refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
        refine Fin.addCases (fun a' => ?_) (fun c' => ?_) k' <;>
          simp only [sideEquiv_castAdd, sideEquiv_natAdd, Fin.val_castAdd, Fin.val_natAdd,
            shiftLetter] <;> intro ha hb
      · have := (e₁ a).isLt
        omega
      · have := (e₁ a).isLt
        omega
      · have := (e₁ a').isLt
        omega
      · simpa only [sideZ, Fin.append_right] using (h5 θ hθ).2 c c' (by omega) (by omega)

/-! ### Framed points of loops side by side -/

/-- A radial map keeps the vertical vector when it keeps the heights. -/
theorem fderiv_radialMap_vertical {a b : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : DifferentiableAt ℝ (radialMap a b id) p) :
    fderiv ℝ (radialMap a b id) p vertical = vertical := by
  have h := HasFDerivAt.hasLineDerivAt hp.hasFDerivAt vertical
  refine HasLineDerivAt.unique h ?_
  have e : (fun t : ℝ => radialMap a b id (p + t • vertical)) =
      fun t => radialMap a b id p + t • vertical := funext fun t => by
    ext k
    fin_cases k <;> simp [radialMap, axisDist, vertical]
  show HasDerivAt _ _ _
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add (radialMap a b id p)

/-- A radial map moves a point in cylindrical coordinates along its half-plane. -/
theorem radialMap_cyl {a b ρ : ℝ} (hρ : 0 < ρ) (z θ : ℝ) :
    radialMap a b id (cyl (ρ, z) θ) = cyl (a * ρ + b, z) θ := by
  have hd : axisDist (cyl (ρ, z) θ) = ρ := by
    simp only [axisDist, cyl_apply_zero, cyl_apply_one]
    rw [show ρ * Real.cos θ * (ρ * Real.cos θ) + ρ * Real.sin θ * (ρ * Real.sin θ) = ρ * ρ by
      linear_combination ρ * ρ * Real.sin_sq_add_cos_sq θ]
    exact Real.sqrt_mul_self hρ.le
  ext k
  fin_cases k <;>
    simp [radialMap, hd, cyl_apply_zero, cyl_apply_one, cyl_apply_two] <;> field_simp

/-- A radial map with constant coefficients is differentiable off the axis. -/
theorem differentiableAt_radialMap (a b : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : 0 < axisDist p) : DifferentiableAt ℝ (radialMap a b id) p := by
  have h := (contDiffOn_radialMap (a := fun _ => a) (b := fun _ => b) (g := fun _ => id)
    contDiff_const contDiff_const contDiff_snd).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
      (s := {q | 0 < axisDist q}) fun q hq => ⟨mem_univ _, hq⟩
  have hc : Continuous fun q : EuclideanSpace ℝ (Fin 3) => Real.sqrt (q 0 * q 0 + q 1 * q 1) := by
    fun_prop
  exact (h.contDiffAt ((isOpen_lt continuous_const hc).mem_nhds hp)).differentiableAt (by simp)

/-- A radial map carries the framed points of a squashed strand to those of the moved strand. -/
theorem image_pushPoints_strand {k : ℕ} {π : Equiv.Perm (Fin k)} {r z : Fin k → ℝ → ℝ}
    (h : IsConfLoop π r z) (a b : ℝ) (j : Fin k) :
    pushPoints (radialMap a b id) ''
        framedPointsOn (fun θ => cyl (squashPos r z j θ) θ) (fun _ => vertical) univ =
      framedPointsOn (fun θ => cyl (a * squash (r j θ) + b, z j θ) θ)
        (fun _ => vertical) univ := by
  have hd : ∀ θ, DifferentiableAt ℝ (radialMap a b id) (cyl (squashPos r z j θ) θ) := fun θ => by
    refine differentiableAt_radialMap a b ?_
    have := (mem_thickening_region_axisDist.1 (cyl_mem_thickening (F := region)
      (fun _ h₁ h₂ => mem_interior_region.2 ⟨h₁, h₂⟩) (p := squashPos r z j θ)
      (one_lt_squash (h.pos j θ)) (squash_lt_two (h.pos j θ)) θ)).1
    linarith
  refine (image_pushPoints_framedPointsOn (γ := fun θ => cyl (squashPos r z j θ) θ)
    ((contDiff_cyl (contDiff_squashPos h j) contDiff_id).differentiable (by simp))
    fun θ _ => hd θ).trans ?_
  congr 1
  · funext θ
    exact radialMap_cyl (zero_lt_one.trans (one_lt_squash (h.pos j θ))) _ _
  · funext θ
    exact fderiv_radialMap_vertical (hd θ)

/-- The framed points of two loops side by side are those of the loops moved into the two
halves. -/
theorem loopPoints_side (h₁ : IsConfLoop σ₁ r₁ z₁) (h₂ : IsConfLoop σ₂ r₂ z₂) :
    loopPoints (sideR r₁ r₂) (sideZ z₁ z₂) =
      pushPoints (radialMap (1 / 2) 1 id) '' loopPoints r₁ z₁ ∪
        pushPoints (radialMap (1 / 2) (1 / 2) id) '' loopPoints r₂ z₂ := by
  simp only [loopPoints, image_iUnion, image_pushPoints_strand h₁, image_pushPoints_strand h₂]
  have e₁ : ∀ a θ, squashPos (sideR r₁ r₂) (sideZ z₁ z₂) (Fin.castAdd n a) θ =
      (1 / 2 * squash (r₁ a θ) + 1, z₁ a θ) := fun a θ => by
    have := h₁.pos a θ
    simp only [squashPos, sideR, sideZ, Fin.append_left, squash, Prod.mk.injEq, and_true]
    field_simp
    ring
  have e₂ : ∀ c θ, squashPos (sideR r₁ r₂) (sideZ z₁ z₂) (Fin.natAdd m c) θ =
      (1 / 2 * squash (r₂ c θ) + 1 / 2, z₂ c θ) := fun c θ => by
    have := h₂.pos c θ
    simp only [squashPos, sideR, sideZ, Fin.append_right, squash, Prod.mk.injEq, and_true]
    field_simp
    ring
  refine subset_antisymm (iUnion_subset fun k => ?_) (union_subset ?_ ?_)
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · simp only [e₁]
      exact (subset_iUnion (fun a => framedPointsOn (fun θ => cyl (1 / 2 * squash (r₁ a θ) + 1,
        z₁ a θ) θ) (fun _ => vertical) univ) a).trans subset_union_left
    · simp only [e₂]
      exact (subset_iUnion (fun c => framedPointsOn (fun θ => cyl (1 / 2 * squash (r₂ c θ) + 1 / 2,
        z₂ c θ) θ) (fun _ => vertical) univ) c).trans subset_union_right
  · refine iUnion_subset fun a => ?_
    have := subset_iUnion (fun k => framedPointsOn
      (fun θ => cyl (squashPos (sideR r₁ r₂) (sideZ z₁ z₂) k θ) θ) (fun _ => vertical) univ)
      (Fin.castAdd n a)
    simpa only [e₁] using this
  · refine iUnion_subset fun c => ?_
    have := subset_iUnion (fun k => framedPointsOn
      (fun θ => cyl (squashPos (sideR r₁ r₂) (sideZ z₁ z₂) k θ) θ) (fun _ => vertical) univ)
      (Fin.natAdd m c)
    simpa only [e₂] using this

/-! ### The two loops of the words -/

/-- The strands of a word, run through over the depths from `c` on, are paths of the depth `Λ`. -/
theorem isBraidPath_delay (w : List (Fin (n - 1) × Bool)) {c Λ : ℝ} (hc : 0 ≤ c)
    (hΛ : c + w.length ≤ Λ) :
    IsBraidPath (strandPerm w) (fun a t => strand w a (t - c)) Λ where
  nonneg := le_trans (by positivity) hΛ
  contDiff a := (contDiff_strand w a).comp (contDiff_id.sub contDiff_const)
  of_nonpos a t ht := strand_of_nonpos w a (by linarith)
  of_le a t ht := strand_of_length_le w a (by linarith)
  re_lt a t := by linarith [(strand_re_mem w a (t - c)).2]

/-- The loop of the delayed strands of a word reads the word where they move and rests before and
after. -/
theorem exists_delayed_loop {F : Set ℂ} (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)
    (w : List (Fin (n - 1) × Bool)) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β)
    (hβ : β ≤ 2 * Real.pi) :
    ∃ (r z : Fin n → ℝ → ℝ) (h : IsConfLoop (strandPerm w) r z),
      loopClass hF h = wordClass hF w ∧ ReadsOn r z w (Equiv.refl _) α β ∧
      IdleOn r (Equiv.refl _) 0 α ∧ IdleOn r (slotsAfter w (Equiv.refl _)) β (2 * Real.pi) := by
  have hπ := Real.pi_pos
  have hl : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
  set δ : ℝ := (β - α) / (w.length + 1) with hδdef
  have hδ : 0 < δ := div_pos (sub_pos.2 hαβ) hl
  have hlen : δ * w.length ≤ β - α := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ hl]
    nlinarith
  set Λ : ℝ := 2 * Real.pi / δ with hΛdef
  have hc : 0 ≤ α / δ := div_nonneg hα hδ.le
  have hΛ : α / δ + w.length ≤ Λ := by
    rw [hΛdef, le_div_iff₀ hδ, add_mul, div_mul_cancel₀ _ hδ.ne']
    linarith
  have hp := isBraidPath_delay w hc hΛ
  have h := isConfLoop_pathLoop hp fun t => strand_injective w _
  have hdepth : ∀ θ, Λ * (θ / (2 * Real.pi)) - α / δ = (θ - α) / δ := fun θ => by
    rw [hΛdef]
    field_simp
  have hr : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a,
      pathLoopR (strandPerm w) (fun a t => strand w a (t - α / δ)) Λ a θ =
        (n : ℝ) - (strand w a ((θ - α) / δ)).re := fun θ hθ a => by
    rw [pathLoopR_of_mem_Icc hp a hθ, hdepth]
  have hz : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a,
      pathLoopZ (strandPerm w) (fun a t => strand w a (t - α / δ)) Λ a θ =
        -(strand w a ((θ - α) / δ)).im := fun θ hθ a => by
    rw [pathLoopZ_of_mem_Icc hp a hθ, hdepth]
  have hI : Icc α β ⊆ Icc 0 (2 * Real.pi) := Icc_subset_Icc hα hβ
  have hread : ReadsOn _ _ w (Equiv.refl (Fin n)) α β :=
    readsOn_of_strand (r := pathLoopR (strandPerm w) (fun a t => strand w a (t - α / δ)) Λ)
      (z := pathLoopZ (strandPerm w) (fun a t => strand w a (t - α / δ)) Λ) (n : ℝ) hδ w
      (Equiv.refl (Fin n)) hαβ (by linarith)
      (fun θ hθ a => hr θ (hI hθ) a) (fun θ hθ a => hz θ (hI hθ) a)
  have hbefore : IdleOn (pathLoopR (strandPerm w) (fun a t => strand w a (t - α / δ)) Λ)
      (Equiv.refl (Fin n)) 0 α := by
    intro θ hθ a b hab
    have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
    have hd : (θ - α) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hθ.2]) hδ.le
    rw [hr θ hθ', hr θ hθ', strand_of_nonpos w _ hd, strand_of_nonpos w _ hd,
      Complex.natCast_re, Complex.natCast_re]
    have : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast hab
    linarith
  have hafter : IdleOn (pathLoopR (strandPerm w) (fun a t => strand w a (t - α / δ)) Λ)
      (slotsAfter w (Equiv.refl (Fin n))) β (2 * Real.pi) := by
    intro θ hθ a b hab
    have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨by linarith [hθ.1], hθ.2⟩
    have hd : ∀ s, β ≤ s → (w.length : ℝ) ≤ (s - α) / δ := fun s hs => by
      rw [le_div_iff₀ hδ]
      linarith
    have hend := hread.idle_end a b hab
    rw [hr β ⟨by linarith, hβ⟩, hr β ⟨by linarith, hβ⟩, strand_of_length_le w _ (hd β le_rfl),
      strand_of_length_le w _ (hd β le_rfl)] at hend
    rwa [hr θ hθ', hr θ hθ', strand_of_length_le w _ (hd θ hθ.1),
      strand_of_length_le w _ (hd θ hθ.1)]
  refine ⟨_, _, h, ?_, hread, hbefore, hafter⟩
  exact loopClass_eq_of_readsOn hF h (ConfHomotopic.refl h)
    (ReadsOn.extend_right (ReadsOn.extend_left hα hbefore hread) hβ hafter)

/-- The annulus is wide enough for squashed loops. -/
theorem mem_interior_region_of (w : ℂ) (h₁ : 1 < ‖w‖) (h₂ : ‖w‖ < 2) :
    w ∈ interior region :=
  mem_interior_region.2 ⟨h₁, h₂⟩

/-- The numbering of two loops side by side, starting from their slots. -/
theorem slotsAfter_side :
    ∀ (u : List (Fin (m - 1) × Bool)) (e₁ : Fin m ≃ Fin m) (e₂ : Fin n ≃ Fin n),
      slotsAfter (u.map (shiftLetter 0 (show 0 + m ≤ m + n by omega))) (sideEquiv e₁ e₂) =
        sideEquiv (slotsAfter u e₁) e₂
  | [], _, _ => rfl
  | l :: u, e₁, e₂ => by
    rw [List.map_cons, slotsAfter, slotsAfter, sideEquiv_trans_left, slotsAfter_side u]

/-- **The stack of two closed braids.** Representatives of the closed braids of `a` and `b`
stack to the closed braid of the two braids side by side, `a` outside. -/
theorem exists_stack_closure (a : BraidGroup m) (b : BraidGroup n) :
    ∃ D₁ D₂ : ClosedLink region,
      Quot.mk _ D₁ = braidClass mem_interior_region_of a ∧
      Quot.mk _ D₂ = braidClass mem_interior_region_of b ∧
      Quot.mk _ (stack D₁ D₂) = braidClass mem_interior_region_of
        (BraidGroup.shiftHom 0 (show 0 + m ≤ m + n by omega) a *
          BraidGroup.shiftHom m (le_refl (m + n)) b) := by
  obtain ⟨u, rfl⟩ := exists_word a
  obtain ⟨w, rfl⟩ := exists_word b
  have hπ := Real.pi_pos
  obtain ⟨r₁, z₁, h₁, hc₁, hr₁, -, hi₁⟩ :=
    exists_delayed_loop mem_interior_region_of u le_rfl Real.pi_pos (by linarith)
  obtain ⟨r₂, z₂, h₂, hc₂, hr₂, hi₂, -⟩ :=
    exists_delayed_loop mem_interior_region_of w Real.pi_pos.le
      (show Real.pi < 2 * Real.pi by linarith) le_rfl
  refine ⟨⟨_, isSurfaceTangle_curves mem_interior_region_of h₁
      (existsUnique_sameCycle_cycleMin _)⟩,
    ⟨_, isSurfaceTangle_curves mem_interior_region_of h₂ (existsUnique_sameCycle_cycleMin _)⟩,
    hc₁.trans (braidClass_mk _ u).symm, hc₂.trans (braidClass_mk _ w).symm, ?_⟩
  have hpts := points_stack
    ⟨_, isSurfaceTangle_curves mem_interior_region_of h₁ (existsUnique_sameCycle_cycleMin _)⟩
    ⟨_, isSurfaceTangle_curves mem_interior_region_of h₂ (existsUnique_sameCycle_cycleMin _)⟩
  rw [points_curves h₁ (existsUnique_sameCycle_cycleMin _),
    points_curves h₂ (existsUnique_sameCycle_cycleMin _), ← loopPoints_side h₁ h₂] at hpts
  have hside := isConfLoop_side h₁ h₂
  rw [mk_eq_loopClass hside hpts, ← mk_map_shiftLetter, ← mk_map_shiftLetter, ← map_mul,
    FreeGroup.mul_mk, braidClass_mk]
  have hid : sideEquiv (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) = Equiv.refl (Fin (m + n)) := by
    ext k : 1
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      simp [sideEquiv_castAdd, sideEquiv_natAdd]
  refine loopClass_eq_of_readsOn mem_interior_region_of hside (ConfHomotopic.refl hside)
    (ι := Equiv.refl (Fin (m + n))) ?_
  rw [← hid]
  refine ReadsOn.append (readsOn_side_left h₁ h₂ hr₁ hi₂) ?_
  rw [slotsAfter_side]
  exact readsOn_side_right h₁ h₂ hr₂ hi₁

end AnnulusLoop

end Homfly
