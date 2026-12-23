/-
Every diagram draws a Kirby tangle in the cube that is in its class.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnRow
import Canon.Lemmas.Kirby.EmbeddedTangle.Induction
import Canon.Lemmas.Kirby.EmbeddedTangle.Rows
import Canon.Lemmas.FurtherNotions.KirbyHandles.ReadUndotted
import Canon.Lemmas.StatementNotions.RelativeCobordism.Directions

/-!
# Drawn Kirby tangles in the class of a diagram

A diagram is the picture of a Kirby tangle in the cube that is in the class of the diagram.  The
Kirby tangle is put together like the diagram.

## Main results

* `Kirby.CubeTangle.exists_isPlanarIsotopic_ring`: the dotted unknot round vertical strands.
* `Kirby.CubeTangle.exists_draws_hasClass`: every diagram draws a Kirby tangle in its class, with
  any ends.
-/

open CategoryTheory Function Metric Set TangleB StatementNotions StatementNotions.KirbyDrawing
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ} {p q r : ℕ}

/-- **The dotted unknot round vertical strands** is moved into the cube by an isotopy of the plane,
and to a flat round disk by an isotopy of the cube. -/
theorem exists_isPlanarIsotopic_ring (v : List Bool) :
    ∃ (M : KirbyTangle v.length 0 1) (X : Finset ℝ) (K : CubeTangle X X) (hw : M.width = 1)
      (hh : M.height = 1) (h₁ : M.source = X) (h₂ : M.target = X) (hv : M.HasVerticalEnds)
      (x r z : ℝ), (KirbyTangle.ring v true).IsPlanarIsotopic M ∧ M.botWord = v ∧ M.topWord = v ∧
        K.IsRow x r z ∧ (∀ e ∈ X, |e - x| < r) ∧ K.IsIsotopic ⟨M, hw, hh, h₁, h₂, hv⟩ := by
  have lv := le_max_left 1 (v.length : ℝ)
  set V : ℝ := max 1 (v.length : ℝ) with hV
  have hV0 : 0 < V := one_pos.trans_le lv
  have hf := FramedTangleB.isIncrDiffeo_const_mul (inv_pos.2 hV0)
  have hg := FramedTangleB.isIncrDiffeo_const_mul one_pos
  let T := (FramedTangleB.strands v).rescale _ _ hf hg (mul_zero _) (mul_zero _)
  have hw : T.width = 1 := inv_mul_cancel₀ hV0.ne'
  have hh : T.height = 1 := one_mul 1
  have hb : T.IsBlackboard := (FramedTangleB.strands_isBlackboard v).rescale _ _ _ _
  set L := (places 0 v).map fun p => (V⁻¹ * p.1, p.2) with hL
  have hc : T.orientedCarrier = strandRays L T.height := by
    rw [hh, hL, ← image_rescale_strandRays _ _ one_pos, ← orientedCarrier_strands_eq]
    exact orientedCarrier_rescale (strands v) hf hg (mul_zero _) (mul_zero _)
  have hT : ∀ j ∈ T.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0 := fun j hj => by
    have h := T.jets_subset_orientedCarrier hj
    rw [hc] at h
    obtain ⟨-, -, -, h1, -, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩
  -- the disk
  set r : ℝ := 1 / 2 - V⁻¹ / 4 with hr
  have hV1 : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ lv
  have hV2 : 0 < V⁻¹ := inv_pos.2 hV0
  have hr' : r ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
  have hx : r < 1 / 2 ∧ 1 / 2 + r < T.width := ⟨by linarith, by linarith⟩
  have hLr : ∀ p ∈ L, p.1 ∈ Ioo (1 / 2 - r) (1 / 2 + r) := by
    intro p hp
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2⟩ := mem_places hp'
    have h3 := mul_le_mul_of_nonneg_left h1 hV2.le
    have h4 := mul_le_mul_of_nonneg_left h2 hV2.le
    rw [zero_add, ← hV, mul_sub, inv_mul_cancel₀ hV0.ne'] at h4
    constructor <;> simp only <;> linarith
  obtain ⟨q, hq, hq', hm⟩ := exists_isMoved_tiltedDisk hT hb hr' hx
  have hLs : L.Pairwise fun p q => p.1 < q.1 :=
    List.pairwise_map.2 ((pairwise_places 0 v).imp fun h => mul_lt_mul_of_pos_left h hV2)
  have hVw : 1 / 4 < V - 1 / 4 ∧ V - 1 / 4 < (KirbyTangle.ring v true).width :=
    ⟨by linarith, sub_lt_self V (by norm_num)⟩
  have h₁ : Kirby.IsRow [] L [] (1 / 2 - r) (1 / 2 + r) T.width :=
    isRow_of_mem .nil hLs .nil (by linarith) (by linarith) hx.2 (by simp) hLr (by simp)
  have h₂ : Kirby.IsRow [] (places 0 v) [] (1 / 4) (V - 1 / 4) (KirbyTangle.ring v true).width :=
    isRow_of_mem .nil (pairwise_places 0 v) .nil (by norm_num) hVw.1 hVw.2 (by simp) (fun p hp => by
      obtain ⟨h1, h2⟩ := mem_places hp
      constructor <;> linarith) (by simp)
  have hc₂ : (KirbyTangle.ring v true).orientedCarrier = strandRays ([] ++ places 0 v ++ []) 1 := by
    rw [List.nil_append, List.append_nil]
    exact orientedCarrier_strands_eq v
  obtain ⟨_, K', hi, hK, hd⟩ := exists_isPlanarIsotopic_of_isRow hb hr' hx hq hq' h₁ (fun p hp => by
      have h := hLr p (by simpa using hp)
      exact ⟨h.1.ne', h.2.ne⟩) (by simpa using hc) rfl h₂ rfl
    (by simp [hL, Function.comp_def]) rfl hc₂ (by
      funext w
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change V / 2 + (V / 2 - 1 / 4) * w.re = _
        simp only [tiltedDisk]
        ring
      · change w.im / 2 = _
        simp only [tiltedDisk]
        ring
      · change 1 / 2 + w.im / 4 = _
        simp only [tiltedDisk]
        ring)
  -- the flat disk
  have hTr : ∀ p ∈ T.carrier, |p.1 - 1 / 2| < r := fun p hp => by
    rw [← T.image_fst_orientedCarrier, hc, mem_image_fst_strandRays] at hp
    obtain ⟨⟨q, hq, e⟩, -⟩ := hp
    have h := hLr q hq
    rw [← e] at h
    exact abs_sub_lt_iff.2 ⟨by linarith [h.2], by linarith [h.1]⟩
  obtain ⟨F, hF, hFd, hrow⟩ := exists_forall_isSqueezed hT hb hr' hx fun p hp => (hTr p hp).ne
  have hv : ∀ {K : KirbyTangle v.length 0 1}, K.toFramedTangleB = T →
      K.toTangleB.HasVerticalEnds := fun {K} hK => by
    rw [hK]
    exact fun i => ⟨1, one_pos, fun t ht => (hT _ (Or.inl ⟨i, t, by simpa using ht, rfl⟩)).2⟩
  obtain ⟨X, hX⟩ : ∃ X, F.source = X := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, F.target = Y := ⟨_, rfl⟩
  have hFw : F.width = 1 := by rw [hF, hw]
  have hFh : F.height = 1 := by rw [hF, hh]
  let K : CubeTangle X Y := ⟨F, hFw, hFh, hX, hY, hv hF⟩
  obtain ⟨rfl, hu, hd', -⟩ := hrow (K := K) ⟨by simp [hFh, K, undotted], by simp [hFh, K, disks]⟩
  obtain ⟨h₁, h₂, h₃, h₄, hK'⟩ := exists_isIsotopic_of_isMoved (K := K) (hv hK) (by
    have h := hm K' hK hd
    rw [← hFd] at h
    change IsMoved F.toFramedTangleB _ K'.toFramedTangleB _
    rw [hF, hK]
    exact h)
  have hW := (FramedTangleB.isRescaling_rescale (FramedTangleB.strands v) hf hg (mul_zero _)
    (mul_zero _)).isotopic.freeEndIsotopic
  refine ⟨K', _, K, h₁, h₂, h₃, h₄, hv hK, 1 / 2, r, 1 / 2, hi, ?_, ?_, ⟨hu, hd'⟩, fun e he =>
    hTr (e, 0, 0) (hF ▸ (K.mem_source_iff e).1 he), hK'⟩
  · rw [hK]
    exact hW.botWord_eq.symm.trans (strands_botWord v)
  · rw [hK]
    exact hW.topWord_eq.symm.trans (strands_topWord v)

/-- The ends on one face of a tangle are end points of arcs. -/
theorem mem_carrier_iff_exists_arc {a c : ℕ} {T : TangleB a c} {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 = 0 ∨ p.2.2 = T.height) (b : Bool) :
    p ∈ T.carrier ↔ ∃ (s : Bool) (i : Fin a), T.arc i (if s = b then 0 else 1) = p := by
  constructor
  · intro h
    obtain ⟨⟨i, s⟩, e⟩ := T.range_endPoint.ge ⟨h, hp⟩
    exact ⟨xor s b, i, by cases s <;> cases b <;> exact e⟩
  · rintro ⟨s, i, rfl⟩
    exact T.arc_mem_carrier i (by split_ifs <;> simp)

/-- **A horizontal shear** does not change the diagrams in whose class a Kirby tangle is. -/
theorem HasClass.xShear {D : KirbyDiagram p q} {K : CubeTangle X Y} (h : HasClass D K)
    {χ : ℝ × ℝ → ℝ} (hχ : IsXShear χ 1) (hc : ∃ δ > 0, (∀ x z, z ≤ δ → χ (x, z) = χ (x, 0)) ∧
      ∀ x z, 1 - δ ≤ z → χ (x, z) = χ (x, 1)) : HasClass D (K.xShear hχ hc) := by
  have hX := Finset.card_image_of_injective X (hχ.isIncrDiffeo 0).strictMono.injective
  have hY := Finset.card_image_of_injective Y (hχ.isIncrDiffeo 1).strictMono.injective
  obtain ⟨δ, hδ, hlo, hhi⟩ := id hc
  refine ⟨hX.trans h.1, hY.trans h.2.1, (Ends.classOf_eq_of_strands (X := K.bottom) (Y := K.top)
    (X' := (K.xShear hχ hc).bottom) (Y' := (K.xShear hχ hc).top) hX hY.symm
      (isIsotopic_of_xShear_ends hχ (fun x z hz => hlo x z (hz.trans hδ.le))
        (fun x z hz => hhi x z (by linarith)) (K.undotted_xShear hχ hc)
          (K.disks_xShear hχ hc))).trans ?_⟩
  rw [h.2.2]
  simp

/-! ### The induction -/

/-- The diagram `D` draws a Kirby tangle in the cube that is in its class, with the directions `v`
and `w` of its ends. -/
def DrawsInClass (D : KirbyDiagram p q) (v w : List Bool) : Prop :=
  ∃ (X Y : Finset ℝ) (K : CubeTangle X Y), Draws D K.toKirbyTangle ∧ HasClass D K ∧
    K.toKirbyTangle.botWord = v ∧ K.toKirbyTangle.topWord = w

namespace DrawsInClass

variable {u v w v' w' : List Bool}

theorem ring (v : List Bool) : DrawsInClass (KirbyDiagram.ring v.length) v v := by
  obtain ⟨M, X, K, hw, hh, h₁, h₂, hv, x, r, z, hM, hb, ht, hK, hr, hi⟩ :=
    exists_isPlanarIsotopic_ring v
  exact ⟨X, X, ⟨M, hw, hh, h₁, h₂, hv⟩, (Draws.ring v true).planarIsotopy hM,
    (hasClass_ring hK hr (by rw [← h₁, M.card_source, hb])).of_twoEquivalent hi.twoEquivalent, hb,
    ht⟩

theorem comp {D : KirbyDiagram p q} {E : KirbyDiagram q r} (h₁ : DrawsInClass D u v)
    (h₂ : DrawsInClass E v w) : DrawsInClass (D.comp E) u w := by
  obtain ⟨X₁, Y₁, K₁, hD, hc₁, rfl, hv₁⟩ := h₁
  obtain ⟨X₂, Y₂, K₂, hE, hc₂, hv₂, rfl⟩ := h₂
  obtain ⟨f, hf, hf0, hfw, hm⟩ := exists_isIncrDiffeo_ends_match K₂.toKirbyTangle.toTangleB
    K₁.toKirbyTangle.toTangleB (hv₂.trans hv₁.symm)
  rw [K₁.width_eq, K₂.width_eq] at hfw
  -- the ends of the upper Kirby tangle are moved to those of the lower one
  have hχ : IsXShear (fun p => f p.1) 1 :=
    ⟨hf.contDiff.comp contDiff_fst, fun _ => hf, fun _ => hf0, fun _ => hfw⟩
  obtain rfl : X₂.image f = Y₁ := by
    ext x
    obtain ⟨x, rfl⟩ := hf.surjective x
    rw [hf.strictMono.injective.mem_finset_image, K₂.mem_source_iff, K₁.mem_target_iff]
    exact (mem_carrier_iff_exists_arc (p := (x, 0, 0)) (Or.inl rfl) false).trans
      ((exists_congr fun s => K₁.height_eq ▸ hm x s).trans
        (mem_carrier_iff_exists_arc (p := (f x, 0, 1)) (Or.inr K₁.height_eq.symm) true).symm)
  have hc : ∃ δ > (0 : ℝ), (∀ x z, z ≤ δ → f x = f x) ∧ ∀ x z, 1 - δ ≤ z → f x = f x :=
    ⟨1, one_pos, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hm' : ∀ (x : ℝ) (s : Bool),
      (∃ i, (K₂.xShear hχ hc).toKirbyTangle.arc i (if s = false then 0 else 1) = (x, 0, 0)) ↔
        ∃ i, K₁.toKirbyTangle.arc i (if s = true then 0 else 1) = (x, 0, 1) := fun x s => by
    obtain ⟨x, rfl⟩ := hf.surjective x
    have h := hm x s
    rw [K₁.height_eq] at h
    rw [← h]
    refine exists_congr fun i => ⟨fun e => ?_, fun e => congrArg (xShearMap fun p => f p.1) e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (hf.strictMono.injective e1) e2
  obtain ⟨K, hK, hb, ht, h⟩ := K₁.exists_isStack_of_match (K₂.xShear hχ hc) hm'
  have hχ' : IsXShear (fun p => f p.1) K₂.toKirbyTangle.width := K₂.width_eq.symm ▸ hχ
  exact ⟨_, _, K, h hD (K₂.draws_xShear hχ hc hE), hc₁.stack (hc₂.xShear hχ hc) hK, hb,
    ht.trans (K₂.toKirbyTangle.toTangleB.freeEndIsotopic_xShear hχ').topWord_eq.symm⟩

theorem tensor {r s : ℕ} {D : KirbyDiagram p q} {E : KirbyDiagram r s} (h₁ : DrawsInClass D v w)
    (h₂ : DrawsInClass E v' w') : DrawsInClass (D.tensor E) (v ++ v') (w ++ w') := by
  obtain ⟨X₁, Y₁, K₁, hD, hc₁, rfl, rfl⟩ := h₁
  obtain ⟨X₂, Y₂, K₂, hE, hc₂, rfl, rfl⟩ := h₂
  obtain ⟨K, hK, hb, ht, h⟩ :=
    exists_isHalves_and_draws K₁ K₂ (fun _ => mem_endHalves) fun _ => mem_endHalves
  exact ⟨_, _, K, h hD hE, hc₁.halves hc₂ hK, hb, ht⟩

/-- **Diagrams without dotted unknots.** -/
theorem of_diagram (f : PROB.Word Turn p q) {v w : FT} {F : v ⟶ w}
    (h : StatementNotions.DrawsClass (diagram f) F) : DrawsInClass (diagram f) v w := by
  obtain ⟨a, c, m, K, hD, hv, hF⟩ := h.exists_draws
  obtain rfl : 0 = m := by
    rw [← hD.numDots_eq, ← eraseDots_diagram f, numDots_eraseDots]
  have hf := FramedTangleB.isIncrDiffeo_const_mul (div_pos one_pos K.width_pos)
  have hg := FramedTangleB.isIncrDiffeo_const_mul (div_pos one_pos K.height_pos)
  have hR := K.isRescaling_rescale hf hg (mul_zero _) (mul_zero _)
  let K' : CubeTangle _ _ := ⟨K.rescale hf hg (mul_zero _) (mul_zero _),
    div_mul_cancel₀ _ K.width_pos.ne', div_mul_cancel₀ _ K.height_pos.ne', rfl, rfl,
    hv.rescale hf hg (mul_zero _) (mul_zero _)⟩
  have hF' : FT.IsMember F K'.toKirbyTangle.toFramedTangleB := (hF.of_freeEndIsotopic
    K.isReparam_eraseDots.symm.fixedEndIsotopic.isotopic.freeEndIsotopic).of_freeEndIsotopic
      (K.toFramedTangleB.isotopic_rescale hf hg (mul_zero _) (mul_zero _)).freeEndIsotopic
  exact ⟨_, _, K', hD.planarIsotopy (isPlanarIsotopic_of_isReparam
    (hasRegularProjection_of_draws hD) hR (.refl _) rfl),
    hasClass_of_isPlain ⟨range_eq_empty (ι := Fin 0) _, v, w, F, ⟨f, rfl, h⟩, hF'⟩, hF'.1⟩

/-- **Every diagram draws a Kirby tangle in its class.** -/
theorem of_drawsClass {p q : ℕ} {D : KirbyDiagram p q} {v w : FT} {F : v ⟶ w}
    (h : StatementNotions.DrawsClass D F) : DrawsInClass D v w := by
  induction h with
  | id v => exact of_diagram (.id v.length) (.id v)
  | crossing v w => exact of_diagram (.braid v.length w.length) (.crossing v w)
  | crossingInv v w => exact of_diagram (.braidInv v.length w.length) (.crossingInv v w)
  | cup s => exact of_diagram (.op .cup) (.cup s)
  | cap s => exact of_diagram (.op .cap) (.cap s)
  | ring h _ =>
    obtain ⟨rfl, rfl⟩ := hasDirections_meridianCircle h.hasDirections
    exact .ring _
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
  | tensor _ _ ih₁ ih₂ => exact ih₁.tensor ih₂

end DrawsInClass

/-- **Every diagram draws a Kirby tangle in the cube that is in its class**, with any ends. -/
theorem exists_draws_hasClass (D : KirbyDiagram p q) (hX : X.card = p) (hY : Y.card = q)
    (h : ∀ x ∈ X ∪ Y, x ∈ Ioo (0 : ℝ) 1) :
    ∃ K : CubeTangle X Y, Draws D K.toKirbyTangle ∧ HasClass D K := by
  obtain ⟨v, w, F, hF⟩ := exists_drawsBetween D
  obtain ⟨X₀, Y₀, K₀, hD, hK₀, -⟩ := DrawsInClass.of_drawsClass hF
  obtain ⟨h₁, h₂⟩ := hK₀.card_eq
  obtain ⟨χ, hχ, hc, rfl, rfl⟩ := exists_isXShear_ends
    (fun x hx => K₀.fst_mem_Ioo ((K₀.mem_source_iff x).1 hx))
    (fun x hx => h x (Finset.mem_union_left _ hx))
    (fun x hx => K₀.fst_mem_Ioo ((K₀.mem_target_iff x).1 hx))
    (fun x hx => h x (Finset.mem_union_right _ hx)) (h₁.trans hX.symm) (h₂.trans hY.symm)
  exact ⟨K₀.xShear hχ hc, K₀.draws_xShear hχ hc hD, hK₀.xShear hχ hc⟩

end Kirby.CubeTangle

end
