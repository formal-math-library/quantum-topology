/-
The co-orientations of two families of levels with one level link agree.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Orientation

/-!
# The determinant of a pair of images

Where two families have the same oriented level link, pairs of vectors that the equations of the
one family make a positive basis are a positive basis for those of the other.

## Main results

* `FloerLinks.Ball.pairDet_pos_of_frameDet_pos`: pairs of vectors completed by one frame.
* `FloerLinks.Ball.pairDet_pos_of_isLevelLink`: the two families.
-/

open Set Filter Lasagna.GlTwo
open scoped ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Two pairs of positive frames with one positive frame of the kernel have images of positive
determinant. -/
theorem pairDet_pos_of_frameDet_pos {D : R3 × ℝ →L[ℝ] ℝ × ℝ} {u w n₁ n₂ a b : R3 × ℝ}
    (hu : D u = 0) (hw : D w = 0) (hli : ∀ x y : ℝ, x • u + y • w = 0 → x = 0 ∧ y = 0)
    (h₁ : D n₁ = (1, 0)) (h₂ : D n₂ = (0, 1)) (hn : 0 < frameDet u w n₁ n₂)
    (hab : 0 < frameDet u w a b) : 0 < pairDet (D a) (D b) := by
  obtain ⟨p, q, ea⟩ := exists_eq_of_apply_eq hu hw hli h₁ h₂ a
  obtain ⟨p', q', eb⟩ := exists_eq_of_apply_eq hu hw hli h₁ h₂ b
  have e : frameDet u w a b = pairDet (D a) (D b) * frameDet u w n₁ n₂ := by
    conv_lhs => rw [ea, eb, frameDet_change_right]
    rfl
  rw [e] at hab
  exact (mul_pos_iff_of_pos_right hn).1 hab

/-- Two families with one level link give one co-orientation there. -/
theorem pairDet_pos_of_isLevelLink {Q Q' : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {W : LevelFamily Q} {W' : LevelFamily Q'} {q : Q}
    {q' : Q'} {L : SpaceLink} (hr' : W'.IsRegular q') (hL : W.IsLevelLink q L)
    (hL' : W'.IsLevelLink q' L) {U : Set (Q × R3)} {g : Q × R3 → ℝ × ℝ} (hg : W.IsEquation U g)
    {U' : Set (Q' × R3)} {g' : Q' × R3 → ℝ × ℝ} (hg' : W'.IsEquation U' g') {x : R3}
    (hx : (q, x) ∈ W.carrier) (hU : (q, x) ∈ U) (hU' : (q', x) ∈ U') {a b : R3}
    (ha : fderiv ℝ g (q, x) (0, a) = (1, 0)) (hb : fderiv ℝ g (q, x) (0, b) = (0, 1)) :
    0 < pairDet (fderiv ℝ g' (q', x) (0, a)) (fderiv ℝ g' (q', x) (0, b)) := by
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((Set.ext_iff.1 hL.1 x).2 hx)
  set v := deriv (L.2 i) s
  have hmem : ∀ s', (q', L.2 i s') ∈ W'.carrier := fun s' =>
    (Set.ext_iff.1 hL'.1 (L.2 i s')).1 (mem_iUnion.2 ⟨i, s', rfl⟩)
  obtain ⟨n₁, hn₁⟩ := hr'.2 U' g' hg' _ ⟨hU', hmem s⟩ (1, 0)
  obtain ⟨n₂, hn₂⟩ := hr'.2 U' g' hg' _ ⟨hU', hmem s⟩ (0, 1)
  set D := fderiv ℝ (g' ∘ pathPoint fun _ : ℝ => q') (L.2 i s, (0 : ℝ))
  have hD : ∀ z : R3 × ℝ, D z = fderiv ℝ g' (q', L.2 i s) (0, z.1) := fun z => by
    rw [LevelFamily.fderiv_comp_pathPoint contDiff_const hg' (z := (L.2 i s, (0 : ℝ))) hU']
    simp [pathPoint]
  have hd : HasDerivAt (fun s' => (L.2 i s', (0 : ℝ))) (v, 0) s :=
    ((L.2.contDiff i).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s 0)
  have hDv : D (v, 0) = 0 := by
    have h := LevelFamily.fderiv_eqn_eq_zero (contDiff_const (c := q')) hd.differentiableAt
      (Eventually.of_forall hmem) hg' hU' (1 : ℝ)
    rwa [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
  have hDt : D (0, 1) = 0 := by rw [hD]; exact map_zero _
  have hli : ∀ y z : ℝ, y • ((v, 0) : R3 × ℝ) + z • ((0, 1) : R3 × ℝ) = 0 → y = 0 ∧ z = 0 := by
    intro y z h
    simp [Prod.ext_iff] at h
    exact ⟨h.1.resolve_right (L.2.deriv_ne_zero i s), h.2⟩
  have hf : ∀ c d : R3, frameDet (v, 0) (0, 1) (c, 0) (d, 0) = planeDet v c d := fun c d => by
    have h := frameDet_collar v c d 1 0 0 1
    simpa using h
  have h := pairDet_pos_of_frameDet_pos hDv hDt hli (n₁ := (n₁, 0)) (n₂ := (n₂, 0))
    (a := (a, 0)) (b := (b, 0)) ((hD _).trans hn₁) ((hD _).trans hn₂)
    ((hf n₁ n₂).symm ▸ hL'.2 U' g' hg' i s hU' n₁ n₂ hn₁ hn₂)
    ((hf a b).symm ▸ hL.2 U g hg i s hU a b ha hb)
  rwa [hD, hD] at h

end FloerLinks.Ball

end
