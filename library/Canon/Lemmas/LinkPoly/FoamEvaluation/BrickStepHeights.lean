/-
Heights of the surfaces in a coloured step at a brick.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickUprights

/-!
# Heights in a step at a brick

In a coloured step at a brick the surface of a pigment cuts the space into regions, whose heights
are those of the pigment below and above the step.  The height on the lower side of a wall is that
of the brick on the lower side of its segment, and on the lower side of the membrane that of the
brick before it is raised or after it is lowered.

* `GlFoam.Brick.stepHeight`: the heights on the lower sides of the triangles.
* `GlFoam.Brick.isLowerHeight_step`: they satisfy the laws of heights at the edges and bindings.
* `GlFoam.Brick.stepHeight_bottomSide`, `GlFoam.Brick.stepHeight_topSide`: the heights over the
  two webs.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)
open Triangulation

variable {N : ℕ} {H H' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- **Heights at upright edges.**  The heights of a pigment on the lower sides of the walls over the
segments at a grid point satisfy the laws of lower heights at the upright edge over it. -/
theorem upright_height {T : ℕ} {V : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}
    {next : Fin T × Fin 3 → Fin T × Fin 3} (hr : IsRightHanded V next) {c : ℤ × ℤ}
    {z₀ z₁ zc : ℝ} (hz : z₀ < z₁) (side : Fin (web H).numEdges → Fin T × Fin 3)
    (hinj : Function.Injective side)
    (hout : ∀ e, (web H).tail e = point c →
      tail V (side e) = (point c, z₀) ∧ head V (side e) = (point c, z₁))
    (hin : ∀ e, (web H).head e = point c →
      tail V (side e) = (point c, z₁) ∧ head V (side e) = (point c, z₀))
    (hapex : ∀ e, V (side e).1 ((side e).2 + 2) =
      ((1 / 2 : ℝ) • ((web H).tail e + (web H).head e), zc))
    (hall : ∀ s, edge V s = s((point c, z₀), (point c, z₁)) →
      ∃ e, ((web H).tail e = point c ∨ (web H).head e = point c) ∧ s = side e)
    {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) (x : Fin N) {η : Fin T → ℤ}
    {pig : Fin T → Finset (Fin N)}
    (hη : ∀ e, η (side e).1 = h x (lowerBrick H (segmentOf H e)))
    (hpig : ∀ e, x ∈ pig (side e).1 ↔ jump (h x) (segmentOf H e) ≠ 0)
    {s : Fin T × Fin 3} (he : edge V s = s((point c, z₀), (point c, z₁))) :
    (∀ s', Triangulation.IsRegular V s → edge V s' = edge V s → η s'.1 = η s.1) ∧
      (IsThick V next s → η (next s).1 = η s.1 ∧
        η (next (next s)).1 = η s.1 + if x ∈ pig (next s).1 then 1 else 0) := by
  have hg : ∀ u, jump H u = 0 → jump (h x) u = 0 := fun u hu => by
    by_contra hj
    exact (hh.jump_eq hj).2 hu
  constructor
  · intro s' hs he'
    obtain ⟨e, ee, rfl⟩ := hall s he
    obtain ⟨f, ef, rfl⟩ := hall s' (he'.trans he)
    rw [hη, hη]
    refine (upright_regular hg (ε := s((point c, z₀), (point c, z₁))) side hinj (fun e h => ?_) ee
      ef hs).symm
    rcases h with h | h
    · rw [edge, (hout e h).1, (hout e h).2]
    · rw [edge, (hin e h).1, (hin e h).2, Sym2.eq_swap]
  · intro hs
    obtain ⟨e, f, g, rfl, hf, hg', h₁, h₂⟩ :=
      upright_order hr hz side hout hin hapex hall hs he
    rw [hg', hf, hη, hη, hη, h₁, h₂, hh.apply_upperBrick x, h₁]
    exact ⟨rfl, by simp only [hpig]⟩

/-- The height of a pigment on the lower sides of the triangles of a step at a brick: for a wall
the height before or after the step on the lower side of its segment, for the membrane the height
below or above it. -/
noncomputable def stepHeight (H H' : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (b a : ℤ × ℤ →₀ ℤ) :
    Fin (polygonSize (web H) (web H') 6) → ℤ :=
  Fin.append (fun i => b (lowerBrick H (segmentOf H (finProdFinEquiv.symm i).1)))
    (Fin.append (fun i => a (lowerBrick H' (segmentOf H' (finProdFinEquiv.symm i).1)))
      fun _ => if H p < H' p then b p else a p)

/-- The height at a wall below. -/
theorem stepHeight_lower (b a : ℤ × ℤ →₀ ℤ) (x : Fin (web H).numEdges × Fin 4) :
    stepHeight H H' p b a (polygonLower (web H) (web H') 6 x) =
      b (lowerBrick H (segmentOf H x.1)) := by
  simp only [stepHeight, polygonLower, Fin.append_left, Equiv.symm_apply_apply]

/-- The height at a wall above. -/
theorem stepHeight_upper (b a : ℤ × ℤ →₀ ℤ) (x : Fin (web H').numEdges × Fin 4) :
    stepHeight H H' p b a (polygonUpper (web H) (web H') 6 x) =
      a (lowerBrick H' (segmentOf H' x.1)) := by
  simp only [stepHeight, polygonUpper, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]

/-- The height at the membrane. -/
theorem stepHeight_membrane (b a : ℤ × ℤ →₀ ℤ) (k : Fin 6) :
    stepHeight H H' p b a (polygonMembrane (web H) (web H') k) =
      if H p < H' p then b p else a p := by
  simp only [stepHeight, polygonMembrane, Fin.append_right]

/-- The polygon of a brick, anticlockwise or clockwise, has the sides of the brick. -/
theorem polygonSides_hex {P : Fin 6 → ℝ × ℝ} (hP : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev) :
    polygonSides P = Finset.univ.image fun k => segmentPair (hexSide p k) := by
  have hside : ∀ k, s(hexPoint p k, hexPoint p (k + 1)) = segmentPair (hexSide p k) := fun k => by
    rcases hexSide_ends p k with ⟨-, h₀, h₁⟩ | ⟨-, h₀, h₁⟩ <;> rw [segmentPair, h₀, h₁]
    exacts [rfl, Sym2.eq_swap]
  rcases hP with rfl | rfl
  · simp only [polygonSides, hside]
  · have hk : ∀ k : Fin 6, Fin.rev (k + 1) + 1 = Fin.rev k := by decide
    ext x
    simp only [polygonSides, Finset.mem_image, Finset.mem_univ, true_and, ← hside,
      Function.comp_apply]
    constructor <;> rintro ⟨k, rfl⟩ <;> refine ⟨Fin.rev (k + 1), ?_⟩ <;>
      simp only [hk, Fin.rev_rev] <;> exact Sym2.eq_swap

/-- The segments at a brick are those along its polygon. -/
theorem segmentPair_mem_iff {P : Fin 6 → ℝ × ℝ} (hP : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev)
    (s : Segment) : segmentPair s ∈ polygonSides P ↔ leftBrick s = p ∨ rightBrick s = p := by
  rw [polygonSides_hex hP, Finset.mem_image]
  constructor
  · rintro ⟨k, -, h⟩
    rw [← segmentPair_injective h]
    exact (hexSide_ends p k).imp And.left And.left
  · intro h
    obtain ⟨k, rfl⟩ := exists_hexSide h
    exact ⟨k, Finset.mem_univ _, rfl⟩

variable {m : ℕ} {P : Fin 6 → ℝ × ℝ} {ε : ℤ} {b a : Fin N → ℤ × ℤ →₀ ℤ}

/-- The heights of a step away from its brick and there. -/
theorem step_apply (hH : H' = H + single p (ε * m))
    (hab : ∀ x, a x = b x + single p (if a x p ≠ b x p then ε else 0)) (x : Fin N) :
    (∀ q ≠ p, H' q = H q ∧ a x q = b x q) ∧ H' p = H p + ε * m ∧
      a x p = b x p + if a x p ≠ b x p then ε else 0 := by
  refine ⟨fun q hq => ⟨by rw [hH]; simp [hq.symm], by rw [hab x]; simp [hq.symm]⟩,
    by rw [hH]; simp, ?_⟩
  conv_lhs => rw [hab x]
  simp

/-- A wall and the membrane that meet at a regular edge have one height on their lower sides. -/
theorem wall_eq_membrane (hm : 0 < m) (hb : IsHeightFamily H b) (ha : IsHeightFamily H' a)
    (hε : ε = 1 ∨ ε = -1) (hH : H' = H + single p (ε * m))
    (hab : ∀ x, a x = b x + single p (if a x p ≠ b x p then ε else 0)) (x : Fin N) {s : Segment}
    (hp : leftBrick s = p ∨ rightBrick s = p) :
    (jump H' s = 0 → b x (lowerBrick H s) = if H p < H' p then b x p else a x p) ∧
      (jump H s = 0 → a x (lowerBrick H' s) = if H p < H' p then b x p else a x p) := by
  obtain ⟨off, h₁, h₂⟩ := step_apply hH hab x
  have hne := leftBrick_ne_rightBrick s
  have jb : jump H s = 0 → jump (b x) s = 0 := fun h => by
    by_contra hj
    exact (hb.jump_eq hj).2 h
  have ja : jump H' s = 0 → jump (a x) s = 0 := fun h => by
    by_contra hj
    exact (ha.jump_eq hj).2 h
  unfold jump at jb ja ⊢
  unfold lowerBrick jump
  rcases hp with rfl | rfl
  · obtain ⟨o₁, o₂⟩ := off _ hne.symm
    rcases hε with rfl | rfl <;> constructor <;> intro h <;> split_ifs <;> omega
  · obtain ⟨o₁, o₂⟩ := off _ hne
    rcases hε with rfl | rfl <;> constructor <;> intro h <;> split_ifs <;> omega

open Classical in
/-- **Heights at regular edges of the middle plane.** -/
theorem middle_regular (h : IsPolygonStep (web H) (web H') m P (hexCentre p))
    (hb : IsHeightFamily H b) (ha : IsHeightFamily H' a)
    (hε : (P = hexPoint p ∧ ε = 1) ∨ (P = hexPoint p ∘ Fin.rev ∧ ε = -1))
    (hH : H' = H + single p (ε * m))
    (hab : ∀ x, a x = b x + single p (if a x p ≠ b x p then ε else 0)) (x : Fin N)
    {t t' : Fin (polygonSize (web H) (web H') 6)} {u w : ℝ × ℝ}
    (hs : Triangulation.IsRegular (polygonVertex (web H) (web H') P (hexCentre p)) (t, 0))
    (ht : s(polygonVertex (web H) (web H') P (hexCentre p) t 0,
      polygonVertex (web H) (web H') P (hexCentre p) t 1) = s((u, (1 / 2 : ℝ)), (w, 1 / 2)))
    (ht' : s(polygonVertex (web H) (web H') P (hexCentre p) t' 0,
      polygonVertex (web H) (web H') P (hexCentre p) t' 1) = s((u, (1 / 2 : ℝ)), (w, 1 / 2))) :
    stepHeight H H' p (b x) (a x) t' = stepHeight H H' p (b x) (a x) t := by
  have hfan := h.toFlowStep.isFanTriangulation
  have hP : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev := hε.imp And.left And.left
  -- two walls and the membrane are too many
  have three : ∀ e e' k, s((web H).tail e, (web H).head e) = s(u, w) →
      s((web H').tail e', (web H').head e') = s(u, w) → s(P k, P (k + 1)) = s(u, w) → False := by
    intro e e' k h₁ h₂ h₃
    have hmem : ∀ t'', s(polygonVertex (web H) (web H') P (hexCentre p) t'' 0,
        polygonVertex (web H) (web H') P (hexCentre p) t'' 1) = s((u, (1 / 2 : ℝ)), (w, 1 / 2)) →
        (t'', (0 : Fin 3)) ∈ sidesAlong (polygonVertex (web H) (web H') P (hexCentre p)) (t, 0) :=
      fun t'' h => (hfan.mem_sidesAlong_rim t (t'', 0)).2 ⟨rfl, h.trans ht.symm⟩
    have hmap : ∀ q r : ℝ × ℝ, s(q, r) = s(u, w) →
        s((q, (1 / 2 : ℝ)), (r, (1 / 2 : ℝ))) = s((u, (1 / 2 : ℝ)), (w, 1 / 2)) := fun q r h => by
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Sym2.eq_swap]
    have m₁ := hmem (polygonLower (web H) (web H') 6 (e, 2)) (by
      rw [(polygonLower_vertices e 2).1, (polygonLower_vertices e 2).2.1]
      exact hmap _ _ h₁)
    have m₂ := hmem (polygonUpper (web H) (web H') 6 (e', 2)) (by
      rw [(polygonUpper_vertices e' 2).1, (polygonUpper_vertices e' 2).2.1]
      exact hmap _ _ (Sym2.eq_swap.trans h₂))
    have m₃ := hmem (polygonMembrane (web H) (web H') k) (by
      rw [(polygonMembrane_vertices k).1, (polygonMembrane_vertices k).2.1]
      exact hmap _ _ h₃)
    have inj := polygonTriangle_inj (Γ := web H) (Γ' := web H') (n := 6)
    have h3 := Finset.card_le_card (Finset.insert_subset m₁ (Finset.insert_subset m₂
      (Finset.singleton_subset_iff.2 m₃)))
    rw [Finset.card_eq_three.2 ⟨_, _, _, fun e' => ?_, fun e' => ?_, fun e' => ?_, rfl⟩] at h3
    · unfold Triangulation.IsRegular at hs
      omega
    · exact absurd (@inj (Sum.inl _) (Sum.inr (Sum.inl _)) (congrArg Prod.fst e')) (by simp)
    · exact absurd (@inj (Sum.inl _) (Sum.inr (Sum.inr _)) (congrArg Prod.fst e')) (by simp)
    · exact absurd (@inj (Sum.inr (Sum.inl _)) (Sum.inr (Sum.inr _)) (congrArg Prod.fst e'))
        (by simp)
  have hpairL := web_pair H
  have hpairU := web_pair H'
  have hεs : ε = 1 ∨ ε = -1 := hε.imp And.right And.right
  -- the segment of a wall next to the membrane
  have LM : ∀ e k, s((web H).tail e, (web H).head e) = s(u, w) → s(P k, P (k + 1)) = s(u, w) →
      b x (lowerBrick H (segmentOf H e)) = if H p < H' p then b x p else a x p := by
    intro e k h₁ h₂
    refine (wall_eq_membrane h.pos hb ha hεs hH hab x ((segmentPair_mem_iff hP _).1
      (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h₂.trans (h₁.symm.trans (hpairL e))⟩))).1 ?_
    by_contra hj
    obtain ⟨e', he'⟩ := exists_segmentOf_eq hj
    exact three e e' k h₁ ((hpairU e').trans (by rw [he', ← hpairL e]; exact h₁)) h₂
  have UM : ∀ e k, s((web H').tail e, (web H').head e) = s(u, w) → s(P k, P (k + 1)) = s(u, w) →
      a x (lowerBrick H' (segmentOf H' e)) = if H p < H' p then b x p else a x p := by
    intro e k h₁ h₂
    refine (wall_eq_membrane h.pos hb ha hεs hH hab x ((segmentPair_mem_iff hP _).1
      (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h₂.trans (h₁.symm.trans (hpairU e))⟩))).2 ?_
    by_contra hj
    obtain ⟨e', he'⟩ := exists_segmentOf_eq hj
    exact three e' e k ((hpairL e').trans (by rw [he', ← hpairU e]; exact h₁)) h₁ h₂
  have LU : ∀ e e', s((web H).tail e, (web H).head e) = s(u, w) →
      s((web H').tail e', (web H').head e') = s(u, w) →
      b x (lowerBrick H (segmentOf H e)) = a x (lowerBrick H' (segmentOf H' e')) := by
    intro e e' h₁ h₂
    have hs : segmentOf H e = segmentOf H' e' :=
      segmentPair_injective ((hpairL e).symm.trans (h₁.trans (h₂.symm.trans (hpairU e'))))
    have hno : ¬ (leftBrick (segmentOf H e) = p ∨ rightBrick (segmentOf H e) = p) := fun hp => by
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 ((segmentPair_mem_iff hP _).2 hp)
      exact three e e' k h₁ h₂ (hk.trans ((hpairL e).symm.trans h₁))
    rw [not_or] at hno
    obtain ⟨off, -, -⟩ := step_apply hH hab x
    rw [← hs]
    unfold lowerBrick jump
    rw [(off _ hno.1).1, (off _ hno.2).1]
    split_ifs
    exacts [(off _ hno.2).2.symm, (off _ hno.1).2.symm]
  rcases polygon_rim_middle ht with ⟨e, rfl, he⟩ | ⟨e, rfl, he⟩ | ⟨k, rfl, hk⟩ <;>
    rcases polygon_rim_middle ht' with ⟨f, rfl, hf⟩ | ⟨f, rfl, hf⟩ | ⟨l, rfl, hl⟩ <;>
    simp only [stepHeight_lower, stepHeight_upper, stepHeight_membrane]
  · rw [(web H).eq_of_ends (he.trans hf.symm)]
  · exact (LU e f he hf).symm
  · exact (LM e l he hl).symm
  · exact LU f e hf he
  · rw [(web H').eq_of_ends (he.trans hf.symm)]
  · exact (UM e l he hl).symm
  · exact LM f k hf hk
  · exact UM f k hf hk

/-- The lower and the higher side of a segment are its two sides. -/
theorem lower_upper_cases (H : ℤ × ℤ →₀ ℤ) (s : Segment) :
    (lowerBrick H s = leftBrick s ∧ upperBrick H s = rightBrick s) ∨
      (lowerBrick H s = rightBrick s ∧ upperBrick H s = leftBrick s) := by
  unfold lowerBrick upperBrick
  split_ifs <;> simp

/-- The centre of a brick is on the left of its sides when they run anticlockwise and on the right
when they run clockwise. -/
theorem det2_side (hε : (P = hexPoint p ∧ ε = 1) ∨ (P = hexPoint p ∘ Fin.rev ∧ ε = -1))
    (k : Fin 6) : (0 < det2 (P (k + 1) - P k) (hexCentre p - P k) ↔ ε = 1) ∧
      (det2 (P (k + 1) - P k) (hexCentre p - P k) < 0 ↔ ε = -1) := by
  have hc := (isConvexFan_hex p).centre_side
  simp only [one_mul] at hc
  rcases hε with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [hc k, (hc k).not_gt]
  · have hk : Fin.rev (k + 1) + 1 = Fin.rev k := by revert k; decide
    have := hc (Fin.rev (k + 1))
    rw [hk] at this
    have e : det2 (hexPoint p (Fin.rev (k + 1)) - hexPoint p (Fin.rev k))
        (hexCentre p - hexPoint p (Fin.rev k)) =
          -det2 (hexPoint p (Fin.rev k) - hexPoint p (Fin.rev (k + 1)))
            (hexCentre p - hexPoint p (Fin.rev (k + 1))) := by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    simp only [Function.comp_apply]
    rw [e]
    simp [this, this.le]

open Classical in
/-- **Heights at bindings of the middle plane.** -/
theorem middle_thick (h : IsPolygonStep (web H) (web H') m P (hexCentre p))
    (hb : IsHeightFamily H b) (ha : IsHeightFamily H' a)
    (hε : (P = hexPoint p ∧ ε = 1) ∨ (P = hexPoint p ∘ Fin.rev ∧ ε = -1))
    (hH : H' = H + single p (ε * m))
    (hab : ∀ x, a x = b x + single p (if a x p ≠ b x p then ε else 0)) (x : Fin N)
    {pig : Fin (polygonSize (web H) (web H') 6) → Finset (Fin N)}
    (hL : ∀ y, x ∈ pig (polygonLower (web H) (web H') 6 y) ↔ jump (b x) (segmentOf H y.1) ≠ 0)
    (hU : ∀ y, x ∈ pig (polygonUpper (web H) (web H') 6 y) ↔ jump (a x) (segmentOf H' y.1) ≠ 0)
    (hM : ∀ k, x ∈ pig (polygonMembrane (web H) (web H') k) ↔ a x p ≠ b x p)
    {s : Fin (polygonSize (web H) (web H') 6) × Fin 3} {u w : ℝ × ℝ}
    (hs : IsThick (polygonVertex (web H) (web H') P (hexCentre p))
      (rightHandNext (polygonVertex (web H) (web H') P (hexCentre p))) s)
    (he : s(polygonVertex (web H) (web H') P (hexCentre p) s.1 0,
      polygonVertex (web H) (web H') P (hexCentre p) s.1 1) = s((u, (1 / 2 : ℝ)), (w, 1 / 2))) :
    let next := rightHandNext (polygonVertex (web H) (web H') P (hexCentre p))
    let η := stepHeight H H' p (b x) (a x)
    η (next s).1 = η s.1 ∧ η (next (next s)).1 = η s.1 + if x ∈ pig (next s).1 then 1 else 0 := by
  intro next η
  obtain ⟨e, e', k, he₁, he₂, hcase⟩ := h.toFlowStep.rim_order hs he
  obtain ⟨d₁, d₂⟩ := det2_side hε k
  have hP : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev := hε.imp And.left And.left
  have hseg : segmentOf H' e' = segmentOf H e :=
    segmentPair_injective ((web_pair H' e').symm.trans (he₂.trans (he₁.symm.trans (web_pair H e))))
  have hp : leftBrick (segmentOf H e) = p ∨ rightBrick (segmentOf H e) = p :=
    (segmentPair_mem_iff hP _).1
      (Finset.mem_image.2 ⟨k, Finset.mem_univ _, he₁.symm.trans (web_pair H e)⟩)
  obtain ⟨u₁, l₁⟩ := upperBrick_eq (H := H) (e := e) hp
  obtain ⟨u₂, l₂⟩ := upperBrick_eq (H := H') (e := e') (hseg ▸ hp)
  obtain ⟨off, h₁, h₂⟩ := step_apply hH hab x
  have ub := hb.apply_upperBrick x (segmentOf H e)
  have ua := ha.apply_upperBrick x (segmentOf H e)
  have hm : (0 : ℤ) < m := by exact_mod_cast h.pos
  have hne := leftBrick_ne_rightBrick (segmentOf H e)
  obtain ⟨q, hq, cb, ca⟩ : ∃ q ≠ p, ((lowerBrick H (segmentOf H e) = p ∧
        upperBrick H (segmentOf H e) = q) ∨ (lowerBrick H (segmentOf H e) = q ∧
          upperBrick H (segmentOf H e) = p)) ∧ ((lowerBrick H' (segmentOf H e) = p ∧
        upperBrick H' (segmentOf H e) = q) ∨ (lowerBrick H' (segmentOf H e) = q ∧
          upperBrick H' (segmentOf H e) = p)) := by
    have cb := lower_upper_cases H (segmentOf H e)
    have ca := lower_upper_cases H' (segmentOf H e)
    rcases hp with hp | hp <;> rw [hp] at cb ca hne
    exacts [⟨_, hne.symm, cb, ca⟩, ⟨_, hne, cb.symm, ca.symm⟩]
  obtain ⟨o₁, o₂⟩ := off q hq
  have flip : ∀ v z : ℝ × ℝ, det2 (v - z) (hexCentre p - z) = -det2 (z - v) (hexCentre p - v) :=
    fun v z => by simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  have tails : ∀ {q r : ℝ × ℝ}, s(q, r) = s(P k, P (k + 1)) →
      (q = P k → det2 (r - q) (hexCentre p - q) = det2 (P (k + 1) - P k) (hexCentre p - P k)) ∧
      (r = P k → det2 (r - q) (hexCentre p - q) = -det2 (P (k + 1) - P k) (hexCentre p - P k)) := by
    intro q r hqr
    have hk := (h.toFlowStep.succ_ne k).1
    rcases Sym2.eq_iff.1 hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => rfl, fun e => absurd e hk⟩
    · exact ⟨fun e => absurd e hk, fun _ => flip _ _⟩
  obtain ⟨t₁, t₂⟩ := tails he₁
  obtain ⟨t₃, t₄⟩ := tails he₂
  rw [hseg] at u₂ l₂
  have fix : ∀ {G : ℤ × ℤ →₀ ℤ} {s : Segment}, ((lowerBrick G s = p ∧ upperBrick G s = q) ∨
      (lowerBrick G s = q ∧ upperBrick G s = p)) →
      (lowerBrick G s = p → upperBrick G s = q) ∧ (upperBrick G s = p → lowerBrick G s = q) := by
    rintro G s (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [⟨fun _ => h₂, fun h => absurd (h₂.symm.trans h) hq⟩,
      ⟨fun h => absurd (h₁.symm.trans h) hq, fun _ => h₁⟩]
  show η (next s).1 = η s.1 ∧ η (next (next s)).1 = η s.1 + if x ∈ pig (next s).1 then 1 else 0
  rcases hcase with ⟨hd, hc⟩ | ⟨hd, hc⟩
  · obtain rfl := d₁.1 hd
    have hlt : H p < H' p := by omega
    rcases hc with ⟨q₁, q₂, hx, hy, hz⟩ | ⟨q₁, q₂, hx, hy, hz⟩ | ⟨q₁, q₂, hx, hy, hz⟩ <;>
      rw [show next (next s) = _ from hz, show next s = _ from hy, hx] <;>
      simp only [η, stepHeight_lower, stepHeight_upper, stepHeight_membrane, hL, hM, hseg,
        if_pos hlt]
    · have i₁ := l₁ (by rw [t₂ q₁]; linarith)
      have i₂ := u₂ (by rw [t₃ q₂]; exact hd)
      rw [i₁, (fix cb).1 i₁] at ub
      rw [i₂, (fix ca).2 i₂] at ua
      rw [i₁, (fix ca).2 i₂]
      omega
    · have i₁ := l₁ (by rw [t₂ q₁]; linarith)
      have i₂ := l₂ (by rw [t₄ q₂]; linarith)
      rw [i₁, i₂]
      omega
    · have i₁ := u₁ (by rw [t₁ q₁]; exact hd)
      have i₂ := u₂ (by rw [t₃ q₂]; exact hd)
      rw [i₁, (fix cb).2 i₁] at ub
      rw [(fix cb).2 i₁, (fix ca).2 i₂]
      omega
  · obtain rfl := d₂.1 hd
    have hlt : ¬ H p < H' p := by omega
    rcases hc with ⟨q₁, q₂, hx, hy, hz⟩ | ⟨q₁, q₂, hx, hy, hz⟩ | ⟨q₁, q₂, hx, hy, hz⟩ <;>
      rw [show next (next s) = _ from hz, show next s = _ from hy, hx] <;>
      simp only [η, stepHeight_lower, stepHeight_upper, stepHeight_membrane, hU, hM, hseg,
        if_neg hlt]
    · have i₁ := u₁ (by rw [t₂ q₁]; linarith)
      have i₂ := l₂ (by rw [t₃ q₂]; exact hd)
      rw [i₂, (fix ca).1 i₂] at ua
      rw [i₂, (fix cb).2 i₁]
      omega
    · have i₁ := u₁ (by rw [t₂ q₁]; linarith)
      have i₂ := u₂ (by rw [t₄ q₂]; linarith)
      rw [i₂, (fix ca).2 i₂] at ua
      rw [(fix cb).2 i₁, (fix ca).2 i₂]
      omega
    · have i₁ := l₁ (by rw [t₁ q₁]; exact hd)
      have i₂ := l₂ (by rw [t₃ q₂]; exact hd)
      rw [i₁, i₂]
      omega

section Uprights

variable (h : IsPolygonStep (web H) (web H') m P (hexCentre p)) {x : Fin N}
  {pig : Fin (polygonSize (web H) (web H') 6) → Finset (Fin N)} {c : ℤ × ℤ}
  {s : Fin (polygonSize (web H) (web H') 6) × Fin 3}

include h

open Classical in
/-- The laws at an upright edge over a point of the first web. -/
theorem lower_upright (hb : IsHeightFamily H b)
    (hL : ∀ y, x ∈ pig (polygonLower (web H) (web H') 6 y) ↔ jump (b x) (segmentOf H y.1) ≠ 0)
    (hs : s.2 = 0)
    (he : edge (polygonVertex (web H) (web H') P (hexCentre p)) s =
      s((point c, (0 : ℝ)), (point c, 1 / 2))) :
    let next := rightHandNext (polygonVertex (web H) (web H') P (hexCentre p))
    let η := stepHeight H H' p (b x) (a x)
    (∀ s', Triangulation.IsRegular (polygonVertex (web H) (web H') P (hexCentre p)) s →
        edge (polygonVertex (web H) (web H') P (hexCentre p)) s' =
          edge (polygonVertex (web H) (web H') P (hexCentre p)) s → η s'.1 = η s.1) ∧
      (IsThick (polygonVertex (web H) (web H') P (hexCentre p)) next s → η (next s).1 = η s.1 ∧
        η (next (next s)).1 = η s.1 + if x ∈ pig (next s).1 then 1 else 0) := by
  intro next η
  have hne : ∀ e, (web H).head e = point c → (web H).tail e ≠ point c := fun e h h' =>
    (web H).tail_ne_head e (h'.trans h.symm)
  refine upright_height (c := c) (z₀ := 0) (z₁ := 1 / 2) (zc := 1 / 4) h.toFlowStep.isRightHanded
    (by norm_num) (fun e => (polygonLower (web H) (web H') 6
      (e, if (web H).tail e = point c then 1 else 3), 0)) (fun e f hef => ?_) (fun e h => ?_)
    (fun e h => ?_) (fun e => ?_) (fun y hy => ?_) hb x (fun e => stepHeight_lower _ _ _)
    (fun e => hL _) he
  · exact (Prod.mk.inj (Sum.inl_injective (@polygonTriangle_inj 6 (web H) (web H')
      (Sum.inl (e, _)) (Sum.inl (f, _)) (congrArg Prod.fst hef)))).1
  · simp [tail, head, polygonLower_vertices, h]
  · simp [tail, head, polygonLower_vertices, h, hne e h]
  · show polygonVertex (web H) (web H') P (hexCentre p) _ (0 + 2) = _
    rw [zero_add, (polygonLower_vertices _ _).2.2, add_comm ((web H).head e)]
    norm_num
  · obtain ⟨t, k⟩ := s
    simp only at hs
    subst hs
    obtain ⟨hy₀, hy₁⟩ := (h.toFlowStep.isFanTriangulation.mem_sidesAlong_rim t y).1 (by
      simp [sidesAlong, hy, he])
    obtain ⟨e, ⟨he', h'⟩ | ⟨he', h'⟩⟩ := polygon_rim_lower (hy₁.trans he)
    · exact ⟨e, Or.inl h', Prod.ext (by simp only [he', if_pos h']) hy₀⟩
    · exact ⟨e, Or.inr h', Prod.ext (by simp only [he', if_neg (hne e h')]) hy₀⟩

open Classical in
/-- The laws at an upright edge under a point of the second web. -/
theorem upper_upright (ha : IsHeightFamily H' a)
    (hU : ∀ y, x ∈ pig (polygonUpper (web H) (web H') 6 y) ↔ jump (a x) (segmentOf H' y.1) ≠ 0)
    (hs : s.2 = 0)
    (he : edge (polygonVertex (web H) (web H') P (hexCentre p)) s =
      s((point c, (1 / 2 : ℝ)), (point c, 1))) :
    let next := rightHandNext (polygonVertex (web H) (web H') P (hexCentre p))
    let η := stepHeight H H' p (b x) (a x)
    (∀ s', Triangulation.IsRegular (polygonVertex (web H) (web H') P (hexCentre p)) s →
        edge (polygonVertex (web H) (web H') P (hexCentre p)) s' =
          edge (polygonVertex (web H) (web H') P (hexCentre p)) s → η s'.1 = η s.1) ∧
      (IsThick (polygonVertex (web H) (web H') P (hexCentre p)) next s → η (next s).1 = η s.1 ∧
        η (next (next s)).1 = η s.1 + if x ∈ pig (next s).1 then 1 else 0) := by
  intro next η
  have hne : ∀ e, (web H').head e = point c → (web H').tail e ≠ point c := fun e h h' =>
    (web H').tail_ne_head e (h'.trans h.symm)
  refine upright_height (c := c) (z₀ := 1 / 2) (z₁ := 1) (zc := 3 / 4) h.toFlowStep.isRightHanded
    (by norm_num) (fun e => (polygonUpper (web H) (web H') 6
      (e, if (web H').tail e = point c then 3 else 1), 0)) (fun e f hef => ?_) (fun e h => ?_)
    (fun e h => ?_) (fun e => ?_) (fun y hy => ?_) ha x (fun e => stepHeight_upper _ _ _)
    (fun e => hU _) he
  · exact (Prod.mk.inj (Sum.inl_injective (Sum.inr_injective (@polygonTriangle_inj 6 (web H)
      (web H') (Sum.inr (Sum.inl (e, _))) (Sum.inr (Sum.inl (f, _))) (congrArg Prod.fst hef))))).1
  · simp [tail, head, polygonUpper_vertices, h]
  · simp [tail, head, polygonUpper_vertices, h, hne e h]
  · show polygonVertex (web H) (web H') P (hexCentre p) _ (0 + 2) = _
    rw [zero_add, (polygonUpper_vertices _ _).2.2]
    norm_num
  · obtain ⟨t, k⟩ := s
    simp only at hs
    subst hs
    obtain ⟨hy₀, hy₁⟩ := (h.toFlowStep.isFanTriangulation.mem_sidesAlong_rim t y).1 (by
      simp [sidesAlong, hy, he])
    obtain ⟨e, ⟨he', h'⟩ | ⟨he', h'⟩⟩ := polygon_rim_upper (hy₁.trans he)
    · exact ⟨e, Or.inl h', Prod.ext (by simp only [he', if_pos h']) hy₀⟩
    · exact ⟨e, Or.inr h', Prod.ext (by simp only [he', if_neg (hne e h')]) hy₀⟩

end Uprights

/-- The height is one on a fan. -/
theorem stepHeight_eq_of_apex {b a : ℤ × ℤ →₀ ℤ} {C : ℝ × ℝ}
    {t t' : Fin (polygonSize (web H) (web H') 6)}
    (h : polygonVertex (web H) (web H') P C t 2 = polygonVertex (web H) (web H') P C t' 2) :
    stepHeight H H' p b a t = stepHeight H H' p b a t' := by
  rcases polygon_fan_cases h with ⟨e, x, y, rfl, rfl⟩ | ⟨e, x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ <;>
    simp only [stepHeight_lower, stepHeight_upper, stepHeight_membrane]

open Classical in
/-- **Heights at the edges of a step.** -/
theorem step_edge (h : IsPolygonStep (web H) (web H') m P (hexCentre p))
    (hb : IsHeightFamily H b) (ha : IsHeightFamily H' a)
    (hε : (P = hexPoint p ∧ ε = 1) ∨ (P = hexPoint p ∘ Fin.rev ∧ ε = -1))
    (hH : H' = H + single p (ε * m))
    (hab : ∀ x, a x = b x + single p (if a x p ≠ b x p then ε else 0)) (x : Fin N)
    {pig : Fin (polygonSize (web H) (web H') 6) → Finset (Fin N)}
    (hL : ∀ y, x ∈ pig (polygonLower (web H) (web H') 6 y) ↔ jump (b x) (segmentOf H y.1) ≠ 0)
    (hU : ∀ y, x ∈ pig (polygonUpper (web H) (web H') 6 y) ↔ jump (a x) (segmentOf H' y.1) ≠ 0)
    (hM : ∀ k, x ∈ pig (polygonMembrane (web H) (web H') k) ↔ a x p ≠ b x p)
    (s : Fin (polygonSize (web H) (web H') 6) × Fin 3) :
    let next := rightHandNext (polygonVertex (web H) (web H') P (hexCentre p))
    let η := stepHeight H H' p (b x) (a x)
    (∀ s', Triangulation.IsRegular (polygonVertex (web H) (web H') P (hexCentre p)) s →
        edge (polygonVertex (web H) (web H') P (hexCentre p)) s' =
          edge (polygonVertex (web H) (web H') P (hexCentre p)) s → η s'.1 = η s.1) ∧
      (IsThick (polygonVertex (web H) (web H') P (hexCentre p)) next s → η (next s).1 = η s.1 ∧
        η (next (next s)).1 = η s.1 + if x ∈ pig (next s).1 then 1 else 0) := by
  intro next η
  have hfan := h.toFlowStep.isFanTriangulation
  obtain ⟨t, k⟩ := s
  by_cases hk : k = 0
  · subst hk
    have rim : ∀ s', edge (polygonVertex (web H) (web H') P (hexCentre p)) s' =
        edge (polygonVertex (web H) (web H') P (hexCentre p)) (t, 0) →
        s'.2 = 0 ∧ s(polygonVertex (web H) (web H') P (hexCentre p) s'.1 0,
          polygonVertex (web H) (web H') P (hexCentre p) s'.1 1) =
            s(polygonVertex (web H) (web H') P (hexCentre p) t 0,
              polygonVertex (web H) (web H') P (hexCentre p) t 1) := fun s' hs' =>
      (hfan.mem_sidesAlong_rim t s').1 (by simp [sidesAlong, hs'])
    have outer : (∀ t', s(polygonVertex (web H) (web H') P (hexCentre p) t' 0,
          polygonVertex (web H) (web H') P (hexCentre p) t' 1) =
            s(polygonVertex (web H) (web H') P (hexCentre p) t 0,
              polygonVertex (web H) (web H') P (hexCentre p) t 1) → t' = t) →
        (∀ s', Triangulation.IsRegular (polygonVertex (web H) (web H') P (hexCentre p)) (t, 0) →
          edge (polygonVertex (web H) (web H') P (hexCentre p)) s' =
            edge (polygonVertex (web H) (web H') P (hexCentre p)) (t, 0) → η s'.1 = η t) ∧
        (IsThick (polygonVertex (web H) (web H') P (hexCentre p)) next (t, 0) →
          η (next (t, 0)).1 = η t ∧ η (next (next (t, 0))).1 =
            η t + if x ∈ pig (next (t, 0)).1 then 1 else 0) := fun hu =>
      ⟨fun s' _ hs' => by rw [hu _ (rim s' hs').2], fun hs => by
        have h3 := hs.1
        rw [IsBinding, Finset.card_eq_one.2 ⟨(t, 0), Finset.eq_singleton_iff_unique_mem.2
          ⟨self_mem_sidesAlong _, fun y hy => ?_⟩⟩] at h3
        · omega
        · obtain ⟨h₁, h₂⟩ := (hfan.mem_sidesAlong_rim t y).1 hy
          exact Prod.ext (hu _ h₂) h₁⟩
    have middle : ∀ u w : ℝ × ℝ, s(polygonVertex (web H) (web H') P (hexCentre p) t 0,
          polygonVertex (web H) (web H') P (hexCentre p) t 1) =
            s((u, (1 / 2 : ℝ)), (w, 1 / 2)) →
        (∀ s', Triangulation.IsRegular (polygonVertex (web H) (web H') P (hexCentre p)) (t, 0) →
          edge (polygonVertex (web H) (web H') P (hexCentre p)) s' =
            edge (polygonVertex (web H) (web H') P (hexCentre p)) (t, 0) → η s'.1 = η t) ∧
        (IsThick (polygonVertex (web H) (web H') P (hexCentre p)) next (t, 0) →
          η (next (t, 0)).1 = η t ∧ η (next (next (t, 0))).1 =
            η t + if x ∈ pig (next (t, 0)).1 then 1 else 0) := fun u w he =>
      ⟨fun s' hs hs' => middle_regular h hb ha hε hH hab x hs he ((rim s' hs').2.trans he),
        fun hs => middle_thick h hb ha hε hH hab x hL hU hM hs he⟩
    rcases polygonTriangle_cases (web H) (web H') t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
    · rcases fin4_eq j with rfl | rfl | rfl | rfl
      · refine outer fun t' ht' => polygon_rim_bottom (ht'.trans ?_)
        rw [(polygonLower_vertices e 0).1, (polygonLower_vertices e 0).2.1]
        rfl
      · refine lower_upright h hb hL rfl (c := source H (segmentOf H e)) ?_
        show s(polygonVertex _ _ _ _ _ 0, polygonVertex _ _ _ _ _ 1) = _
        rw [(polygonLower_vertices e 1).1, (polygonLower_vertices e 1).2.1]
        rfl
      · refine middle ((web H).tail e) ((web H).head e) ?_
        rw [(polygonLower_vertices e 2).1, (polygonLower_vertices e 2).2.1]
        rfl
      · refine lower_upright h hb hL rfl (c := target H (segmentOf H e)) ?_
        show s(polygonVertex _ _ _ _ _ 0, polygonVertex _ _ _ _ _ 1) = _
        rw [(polygonLower_vertices e 3).1, (polygonLower_vertices e 3).2.1]
        exact Sym2.eq_swap
    · rcases fin4_eq j with rfl | rfl | rfl | rfl
      · refine outer fun t' ht' => polygon_rim_top (ht'.trans ?_)
        rw [(polygonUpper_vertices e 0).1, (polygonUpper_vertices e 0).2.1]
        rfl
      · refine upper_upright h ha hU rfl (c := target H' (segmentOf H' e)) ?_
        show s(polygonVertex _ _ _ _ _ 0, polygonVertex _ _ _ _ _ 1) = _
        rw [(polygonUpper_vertices e 1).1, (polygonUpper_vertices e 1).2.1]
        exact Sym2.eq_swap
      · refine middle ((web H').head e) ((web H').tail e) ?_
        rw [(polygonUpper_vertices e 2).1, (polygonUpper_vertices e 2).2.1]
        rfl
      · refine upper_upright h ha hU rfl (c := source H' (segmentOf H' e)) ?_
        show s(polygonVertex _ _ _ _ _ 0, polygonVertex _ _ _ _ _ 1) = _
        rw [(polygonUpper_vertices e 3).1, (polygonUpper_vertices e 3).2.1]
        rfl
    · refine middle (P j) (P (j + 1)) ?_
      rw [(polygonMembrane_vertices j).1, (polygonMembrane_vertices j).2.1]
  · refine ⟨fun s' _ hs' => stepHeight_eq_of_apex ((spoke_sides hfan t hk).2 s' ?_),
      fun hs => absurd (hfan.rim_of_binding hs.1) hk⟩
    simp [sidesAlong, hs']

section Coloured

variable (h : IsPolygonStep (web H) (web H') m P (hexCentre p))
  (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) {b : HeightFamily H N} {a : HeightFamily H' N}

/-- A coloured step at a brick moves the heights of the pigments of the membrane. -/
theorem moved_of_step (hε : (P = hexPoint p ∧ ε = 1) ∨ (P = hexPoint p ∘ Fin.rev ∧ ε = -1))
    {c : Colouring N h.foam}
    (hb : (FoamBetween.polygonStep h D).bottomPigments c = familyColouring H b.1)
    (ha : (FoamBetween.polygonStep h D).topPigments c = familyColouring H' a.1) :
    c.1 h.membraneFacet = Finset.univ.filter (fun x => a.1 x p ≠ b.1 x p) ∧
      ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then ε else 0) :=
  step_moved h D (fun g u v => by
      rcases hε with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(netFlow_add_single g p u v).1, (netFlow_add_single g p u v).2])
    (by rcases hε with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide) b a c hb ha

/-- **Heights of a coloured step.**  In a step at a brick the heights of a pigment below and above
are heights of its surface on the lower sides of the triangles. -/
theorem isLowerHeight_step (hε : (P = hexPoint p ∧ ε = 1) ∨ (P = hexPoint p ∘ Fin.rev ∧ ε = -1))
    (hH : H' = H + single p (ε * m)) {c : Colouring N h.foam}
    (hb : (FoamBetween.polygonStep h D).bottomPigments c = familyColouring H b.1)
    (ha : (FoamBetween.polygonStep h D).topPigments c = familyColouring H' a.1) (x : Fin N) :
    c.IsLowerHeight x (stepHeight H H' p (b.1 x) (a.1 x)) := by
  obtain ⟨hS, hab⟩ := moved_of_step h D hε hb ha
  have hpig := h.pigments_eq D c
  have key := step_edge h b.2 a.2 hε hH hab x (pig := c.pigments)
    (fun y => by rw [hpig, polygonPigments_lower, congrFun hb y.1]; simp [familyColouring])
    (fun y => by rw [hpig, polygonPigments_upper, congrFun ha y.1]; simp [familyColouring])
    (fun k => by rw [hpig, polygonPigments_membrane, hS]; simp)
  exact ⟨fun t t' ⟨_, k, k', he, hr⟩ => ((key (t, k)).1 (t', k') hr he.symm).symm,
    fun s hs => ((key s).2 hs).1, fun s hs => ((key s).2 hs).2⟩

/-- The height at a bottom edge of a step. -/
theorem stepHeight_bottomSide (g g' : ℤ × ℤ →₀ ℤ) (e : Fin (web H).numEdges) :
    stepHeight H H' p g g' ((FoamBetween.polygonStep h D).bottomSide e).1 =
      g (lowerBrick H (segmentOf H e)) := by
  obtain ⟨h₀, h₁, -⟩ := (FoamBetween.polygonStep h D).bottomSide_spec e
  have hv := polygonLower_vertices (Γ := web H) (Γ' := web H') (P := P) (C := hexCentre p) e 0
  have hs := (h.toFlowStep.isFanTriangulation.mem_sidesAlong_rim (polygonLower _ _ 6 (e, 0))
    ((FoamBetween.polygonStep h D).bottomSide e)).1 (by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (congrArg₂ (s(·, ·)) h₀ h₁).trans ?_⟩
      show _ = s(polygonVertex _ _ _ _ _ 0, polygonVertex _ _ _ _ _ 1)
      rw [hv.1, hv.2.1]
      rfl)
  rw [polygon_rim_bottom (hs.2.trans (by rw [hv.1, hv.2.1]; rfl)), stepHeight_lower]

/-- The height at a top edge of a step. -/
theorem stepHeight_topSide (g g' : ℤ × ℤ →₀ ℤ) (e : Fin (web H').numEdges) :
    stepHeight H H' p g g' ((FoamBetween.polygonStep h D).topSide e).1 =
      g' (lowerBrick H' (segmentOf H' e)) := by
  obtain ⟨h₀, h₁, -⟩ := (FoamBetween.polygonStep h D).topSide_spec e
  have hv := polygonUpper_vertices (Γ := web H) (Γ' := web H') (P := P) (C := hexCentre p) e 0
  have hs := (h.toFlowStep.isFanTriangulation.mem_sidesAlong_rim (polygonUpper _ _ 6 (e, 0))
    ((FoamBetween.polygonStep h D).topSide e)).1 (by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (congrArg₂ (s(·, ·)) h₀ h₁).trans ?_⟩
      show _ = s(polygonVertex _ _ _ _ _ 0, polygonVertex _ _ _ _ _ 1)
      rw [hv.1, hv.2.1]
      rfl)
  rw [polygon_rim_top (hs.2.trans (by rw [hv.1, hv.2.1]; rfl)), stepHeight_upper]

end Coloured

end Brick

end GlFoam
