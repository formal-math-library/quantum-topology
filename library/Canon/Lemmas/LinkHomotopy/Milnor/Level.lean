/-
Values of connections on curves in horizontal levels.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.Value
import Canon.Lemmas.LinkHomotopy.Colouring.PlaneHom

/-!
# Values on horizontal curves

A connection that is the lift of a plane connection outside the cylinder gives a curve in the
bottom or the top level the plane value of its projection, conjugated by vertical segments that
lead out of the cylinder.  Along the wall a vertical segment that crosses the cylinder has trivial
value.

## Main definitions and results

* `LinkHomotopy.levelPath`: a plane curve at a height.
* `LinkHomotopy.pathValue_levelPath`, `LinkHomotopy.apply_vertical_eq_one`,
  `LinkHomotopy.apply_wall_eq_one`.
-/

open Set Metric DiscStringLink
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

/-- A curve of the plane at the height `h`. -/
def levelPath (h : ℝ) {x y : ℂ} (γ : Path x y) : Path ((x, h) : ℂ × ℝ) (y, h) :=
  γ.map (f := fun z : ℂ => ((z, h) : ℂ × ℝ)) (by fun_prop)

@[simp]
theorem levelPath_apply (h : ℝ) {x y : ℂ} (γ : Path x y) (t : I) :
    levelPath h γ t = (γ t, h) :=
  rfl

variable {G : Type*} [Group G]

/-- The value on a reversed path is the inverse value. -/
theorem pathValue_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {c : E → E → G} (hc : IsFlatOn U c) (hU : IsOpen U) {x y : E} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ U) : pathValue c _ _ γ.symm = (pathValue c _ _ γ)⁻¹ := by
  have hcoc := hc.isCocycleOn_pathValue hU
  have h := hcoc.2 (γ.trans γ.symm) (Path.refl x) (Path.trans_mem hγ (Path.symm_mem hγ))
    (fun _ => γ.source ▸ hγ 0) (Path.Homotopic.of_forall_eq
      (p' := (γ.subtypeMk hγ).trans (γ.subtypeMk hγ).symm) (q' := Path.refl _)
      (fun t => Subtype.ext (by
        simp only [Path.coe_subtypeMk_apply, Path.trans_apply]
        split_ifs <;> rfl))
      (fun t => rfl) (Path.Homotopic.trans_symm _))
  rw [hcoc.1 _ _ hγ (Path.symm_mem hγ), hcoc.refl (γ.source ▸ hγ 0)] at h
  exact eq_inv_of_mul_eq_one_right h

variable {m : ℕ} {q : Fin m → ℂ} {z : ℂ} {U : Set (ℂ × ℝ)} {c : ℂ × ℝ → ℂ × ℝ → G}
  {P : ℂ → ℂ → G}

/-- A plane connection pulled back along the projection. -/
theorem isFlatOn_comp_fst (hP : IsFlatOn (range q)ᶜ P) :
    IsFlatOn {w : ℂ × ℝ | w.1 ∉ range q} fun x y => P x.1 y.1 := fun x y w h => hP _ _ _ <| by
  refine Subset.trans ?_ (image_subset_iff.2 h)
  exact (convexHull_min (by rintro _ (rfl | rfl | rfl) <;>
      exact ⟨_, subset_convexHull ℝ _ (by simp), rfl⟩)
    ((convex_convexHull ℝ _).linear_image (LinearMap.fst ℝ ℂ ℝ)))

variable (hU : IsOpen U) (hc : IsFlatOn U c) (ho : outside q z ⊆ U)
  (hagree : ∀ x y, segment ℝ x y ⊆ outside q z → c x y = P x.1 y.1)
include hU hc ho hagree

/-- A curve at the height `h₁` outside the cylinder has the plane value, and a curve at another
height has this value conjugated by the vertical segments to that level. -/
theorem pathValue_levelPath (hP : IsFlatOn (range q)ᶜ P) {h₀ h₁ : ℝ} (hh : h₁ ∉ Icc (0 : ℝ) 1)
    {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ∉ range q)
    (hstrip : ∀ t, ∀ s ∈ segment ℝ h₀ h₁, (γ t, s) ∈ U) :
    pathValue c _ _ (levelPath h₀ γ) =
      c (x, h₀) (x, h₁) * pathValue P _ _ γ * (c (y, h₀) (y, h₁))⁻¹ := by
  have hcoc := hc.isCocycleOn_pathValue hU
  have := unitInterval.simplyConnectedSpace_prod
  let g : C(I × I, ℂ × ℝ) := ⟨fun w => (γ w.1, (1 - (w.2 : ℝ)) • h₀ + (w.2 : ℝ) • h₁), by fun_prop⟩
  have hg : ∀ w, g w ∈ U := fun w => hstrip _ _
    ⟨1 - (w.2 : ℝ), w.2, by linarith [w.2.2.2], w.2.2.1, by ring, rfl⟩
  let idp : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  have e := hcoc.map_eq g hg ((idp.prod (Path.refl (0 : I))).trans ((Path.refl (1 : I)).prod idp))
    (((Path.refl (0 : I)).prod idp).trans (idp.prod (Path.refl (1 : I))))
  rw [hcoc.map_trans g hg, hcoc.map_trans g hg] at e
  have hside : ∀ (u : I) {w : ℂ}, γ u = w →
      pathValue c _ _ (((Path.refl u).prod idp).map g.continuous) = c (w, h₀) (w, h₁) := by
    rintro u w rfl
    have hK : ∀ t, ((Path.refl u).prod idp).map g.continuous t ∈
        segment ℝ ((γ u, h₀) : ℂ × ℝ) (γ u, h₁) := fun t => by
      refine ⟨1 - (t : ℝ), t, by linarith [t.2.2], t.2.1, by ring, Prod.ext ?_ rfl⟩
      exact Convex.combo_self (by ring) _
    rw [hc.pathValue_eq_of_convex hU (convex_segment _ _) (fun v hv => ?_) _ hK]
    · congr 1 <;> simp [g]
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
      refine (Eq.mpr (congrArg (· ∈ U) ?_) (hstrip u _ ⟨a, b, ha, hb, hab, rfl⟩))
      exact Prod.ext (Convex.combo_self hab _) rfl
  rw [hside 1 γ.target, hside 0 γ.source] at e
  have h0 : pathValue c _ _ ((idp.prod (Path.refl (0 : I))).map g.continuous) =
      pathValue c _ _ (levelPath h₀ γ) :=
    VanKampen.congr_of_forall_eq (pathValue c) _ _ fun t => Prod.ext rfl (by simp [g])
  set U' : Set (ℂ × ℝ) := {w | w.1 ∉ range q ∧ w.2 ∉ Icc (0 : ℝ) 1}
  have hU' : IsOpen U' :=
    (isOpen_compl_punctures q |>.preimage continuous_fst).inter
      (isClosed_Icc.isOpen_compl.preimage continuous_snd)
  have hout : U' ⊆ outside q z := fun w hw =>
    ⟨fun hcyl => absurd hcyl.2 hw.2, fun j h => hw.1 ⟨j, h.symm⟩⟩
  have hlev : ∀ t, levelPath h₁ γ t ∈ U' := fun t => ⟨hγ t, hh⟩
  have h1 : pathValue c _ _ ((idp.prod (Path.refl (1 : I))).map g.continuous) =
      pathValue P _ _ γ := by
    refine (VanKampen.congr_of_forall_eq (pathValue c)
      ((idp.prod (Path.refl (1 : I))).map g.continuous) (levelPath h₁ γ)
      fun t => Prod.ext rfl (by simp [g])).trans ?_
    refine ((hc.mono (hout.trans ho)).map_pathValue hU'
      (c' := fun v w => P v.1 w.1) (isFlatOn_comp_fst hP)
      ((isOpen_compl_punctures q).preimage continuous_fst) (fun w hw => hw.1) (MonoidHom.id G)
      (fun v w hvw => hagree v w (hvw.trans hout)) _ hlev).trans ?_
    rw [pathValue_map P continuous_fst]
    exact VanKampen.congr_of_forall_eq (pathValue P) _ _ fun t => rfl
  rw [h0, h1] at e
  exact eq_mul_inv_of_mul_eq e

omit hU hc ho in
/-- A vertical segment over `z` that leaves the cylinder at once has trivial value. -/
theorem apply_vertical_eq_one (hP : IsFlatOn (range q)ᶜ P) (hzq : ∀ j, z ≠ q j) {h₀ h₁ : ℝ}
    (hseg : ∀ s ∈ segment ℝ h₀ h₁, s ∈ Icc (0 : ℝ) 1 → s = 0 ∨ s = 1) :
    c (z, h₀) (z, h₁) = 1 := by
  rw [hagree _ _ ?_]
  · exact hP.apply_self fun ⟨j, hj⟩ => hzq j hj.symm
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have h1 : (a • ((z, h₀) : ℂ × ℝ) + b • (z, h₁)).1 = z := Convex.combo_self hab _
  refine ⟨fun hcyl => ?_, fun j => by rw [h1]; exact hzq j⟩
  rcases hseg _ ⟨a, b, ha, hb, hab, rfl⟩ hcyl.2 with h | h
  · exact Or.inl (Prod.ext h1 h)
  · exact Or.inr (Prod.ext h1 h)

omit hU ho in
/-- Along the wall the vertical segments that cross the cylinder have trivial value. -/
theorem apply_wall_eq_one (hP : IsFlatOn (range q)ᶜ P) (hq : ∀ j, ‖q j‖ < 1) {b : ℂ}
    (hb : ‖b‖ = 1) (hwall : ∀ w : ℂ × ℝ, w.1 ∈ segment ℝ b (2 • b) → w.2 ∈ Icc (-1 : ℝ) 2 → w ∈ U) :
    c (b, -1) (b, 2) = 1 := by
  have hnorm : ∀ w ∈ segment ℝ b (2 • b), 1 ≤ ‖w‖ := by
    rintro _ ⟨r, s, hr, hs, hrs, rfl⟩
    rw [two_nsmul, smul_add, ← add_assoc, ← add_smul, ← add_smul, norm_smul, hb, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hnq : ∀ w ∈ segment ℝ b (2 • b), ∀ j, w ≠ q j := fun w hw j e => by
    linarith [hnorm w hw, e ▸ hq j]
  have hK : Convex ℝ (segment ℝ b (2 • b) ×ˢ Icc (-1 : ℝ) 2) :=
    (convex_segment _ _).prod (convex_Icc _ _)
  have hsub : segment ℝ b (2 • b) ×ˢ Icc (-1 : ℝ) 2 ⊆ U := fun w hw => hwall w hw.1 hw.2
  have m0 : ∀ {w : ℂ}, w ∈ segment ℝ b (2 • b) → ∀ {h : ℝ}, h = -1 ∨ h = 2 →
      ((w, h) : ℂ × ℝ) ∈ segment ℝ b (2 • b) ×ˢ Icc (-1 : ℝ) 2 := fun hw h hh =>
    ⟨hw, by rcases hh with rfl | rfl <;> norm_num⟩
  have hb1 := left_mem_segment ℝ b (2 • b)
  have hb2 := right_mem_segment ℝ b (2 • b)
  have hlevel : ∀ {v w : ℂ}, v ∈ segment ℝ b (2 • b) → w ∈ segment ℝ b (2 • b) → ∀ {h : ℝ},
      h ∉ Icc (0 : ℝ) 1 → c (v, h) (w, h) = P v w := fun {v w} hv hw {h} hh => by
    rw [hagree]
    rintro _ ⟨r, s, hr, hs, hrs, rfl⟩
    have e : (r • ((v, h) : ℂ × ℝ) + s • (w, h)).2 = h := Convex.combo_self hrs _
    exact ⟨fun hcyl => absurd (e ▸ hcyl.2) hh,
      hnq _ ((convex_segment _ _) hv hw hr hs hrs)⟩
  have hvert : c (2 • b, -1) (2 • b, 2) = P (2 • b) (2 • b) := by
    rw [hagree]
    rintro _ ⟨r, s, hr, hs, hrs, rfl⟩
    have e : (r • ((2 • b, -1) : ℂ × ℝ) + s • (2 • b, 2)).1 = 2 • b :=
      Convex.combo_self hrs _
    refine ⟨fun hcyl => ?_, fun j => by rw [e]; exact hnq _ hb2 j⟩
    have := mem_closedBall_zero_iff.1 hcyl.1
    rw [e, two_nsmul, ← two_smul ℝ, norm_smul, hb] at this
    norm_num at this
  rw [← hc.mul_eq hK hsub (m0 hb1 (Or.inl rfl)) (m0 hb2 (Or.inr rfl)) (m0 hb1 (Or.inr rfl)),
    ← hc.mul_eq hK hsub (m0 hb1 (Or.inl rfl)) (m0 hb2 (Or.inl rfl)) (m0 hb2 (Or.inr rfl)),
    hlevel hb1 hb2 (by norm_num), hlevel hb2 hb1 (by norm_num), hvert]
  have hPK := fun w hw => show w ∈ (range q)ᶜ from fun ⟨j, hj⟩ => hnq w hw j hj.symm
  rw [hP.mul_eq (convex_segment _ _) hPK hb1 hb2 hb2,
    hP.mul_eq (convex_segment _ _) hPK hb1 hb2 hb1, hP.apply_self (hPK b hb1)]

end LinkHomotopy

end
