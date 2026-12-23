/-
Relations between the generators of the dotted Temperley-Lieb category as dotted surfaces.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Generators
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Zigzag

/-!
# Relations between the generators

The dotted surfaces of the dot, the cup and the cap satisfy the interchange law, the zigzags and the
slides of a dot along a cup and a cap, and two dots on a strand vanish.

## Main definitions

* `FurtherNotions.AnnularCobordism.genMor`: the class of the surface of a generator.

## Main results

* `FurtherNotions.AnnularCobordism.genMor_comm`: the interchange law.
* `FurtherNotions.AnnularCobordism.genMor_zigzag`, `FurtherNotions.AnnularCobordism.genMor_zigzag'`: the
  zigzags.
* `FurtherNotions.AnnularCobordism.genMor_dotCap`, `FurtherNotions.AnnularCobordism.genMor_dotCup`: the
  slides of a dot.
* `FurtherNotions.AnnularCobordism.genMor_dotSq`: two dots on a strand.
-/

open Set FoamCat TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open Block DottedSurface

variable {k : Type*} [CommRing k]

/-- Points on a continuous graph of radii are joined. -/
theorem joinedIn_graph {W : Set (ℂ × ℝ)} {f : ℝ → ℝ} (hf : Continuous f) {s t : ℝ}
    (h : ∀ u ∈ uIcc s t, (((f u : ℝ) : ℂ), u) ∈ W) :
    JoinedIn W (((f s : ℝ) : ℂ), s) (((f t : ℝ) : ℂ), t) := by
  have h1 : JoinedIn (uIcc s t) s t :=
    ((convex_uIcc s t).isPathConnected nonempty_uIcc).joinedIn s left_mem_uIcc t right_mem_uIcc
  refine (h1.map_continuousOn (f := fun u : ℝ => (((f u : ℝ) : ℂ), u)) (by fun_prop)).mono ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- A point of positive real radius on the surface of a picture made of pieces. -/
theorem mem_surface_picture {L : List Block} {s : ℝ} {n m : ℕ} {hn : (L.map dom).sum = n}
    {hm : (L.map cod).sum = m} {r t : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ), t) ∈ (picture L s hn hm).surface.carrier ↔ r - 1 / 2 ∈ slice L s t := by
  show ‖(r : ℂ)‖ - 1 / 2 ∈ slice L s t ↔ _
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

/-- The points at one level of a piece among vertical strands: those on the `a` strands to its left,
those of the piece, and those on the `b` strands to its right. -/
theorem mem_slice_layer {a b : ℕ} {B : Block} {s t x : ℝ} :
    x ∈ slice (layer a B b) s t ↔ (∃ i < a, x = i + 1 / 2) ∨ B.fn s t (x - a) = 0 ∨
      ∃ i < b, x - a - B.width s t = i + 1 / 2 := by
  rw [layer, mem_slice_append, mem_slice_append, mem_slice_replicate_strand,
    mem_slice_replicate_strand, totalWidth_replicate_strand]
  simp [slice, totalWidth]

/-- The class of the surface of a generator. -/
def genMor (k : Type*) [CommRing k] (g : DottedTLGen) (a b : ℕ) {n m : ℕ} (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) : Mor k (roundCurve n) (roundCurve m) := cls k (genSurface g a b hn hm)

/-- The circle of radius `i + 1` belongs to the round curve with `n` circles when `i < n`. -/
theorem mem_circles {i n : ℕ} (h : i < n) : (((i + 1 : ℝ)) : ℂ) ∈ (roundCurve n).carrier :=
  ⟨i, h, by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]⟩

/-- The dot among strands is a dotted cylinder. -/
theorem genSurface_dot (a b : ℕ) {n : ℕ} (hn : a + DottedTLGen.dot.dom + b = n)
    (hm : a + DottedTLGen.dot.cod + b = n) (h : a < n) :
    genSurface .dot a b hn hm =
      dottedCylinder (roundCurve n) ((a + 1 : ℝ) : ℂ) (mem_circles h) := by
  have hn' : a + 1 + b = n := hn
  refine DottedSurface.ext (ext fun q => ?_) rfl
  show ‖q.1‖ - 1 / 2 ∈ slice (layer a strand b) 0 q.2 ↔ q ∈ circles n ×ˢ univ
  rw [layer_strand, mem_slice_replicate_strand, hn']
  simp only [circles, mem_prod, mem_univ, and_true, mem_ofPred_eq]
  exact exists_congr fun i => and_congr_right fun _ => by constructor <;> intro h <;> linarith

/-- Generators other than the dot have no dots. -/
theorem genSurface_eq {g : DottedTLGen} (hg : g ≠ .dot) (a b : ℕ) {n m : ℕ} (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) : genSurface g a b hn hm = (genPicture g a b hn hm).surface := by
  rcases g with _ | _ | _
  exacts [absurd rfl hg, rfl, rfl]

/-- The points of the surface of a generator. -/
theorem carrier_genSurface (g : DottedTLGen) (a b : ℕ) {n m : ℕ} (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) :
    (genSurface g a b hn hm).carrier = (genPicture g a b hn hm).surface.carrier := by
  rcases g with _ | _ | _ <;> rfl

/-- The strands on the left of a generator are vertical. -/
theorem mem_genSurface_left {g : DottedTLGen} {a b n m : ℕ} {hn : a + g.dom + b = n}
    {hm : a + g.cod + b = m} {i : ℕ} (hi : i < a) (t : ℝ) :
    (((i + 1 : ℝ) : ℂ), t) ∈ (genSurface g a b hn hm).carrier := by
  rw [carrier_genSurface, genPicture, mem_surface_picture (by positivity), mem_slice_layer]
  exact Or.inl ⟨i, hi, by ring⟩

/-- The strands on the right of a generator. -/
theorem mem_genSurface_right {g : DottedTLGen} {a b n m : ℕ} {hn : a + g.dom + b = n}
    {hm : a + g.cod + b = m} {i : ℕ} (hi : i < b) (t : ℝ) :
    (((a + (genBlock g).width 0 t + i + 1 : ℝ) : ℂ), t) ∈ (genSurface g a b hn hm).carrier := by
  have := (genBlock g).width_nonneg 0 t
  rw [carrier_genSurface, genPicture, mem_surface_picture (by positivity), mem_slice_layer]
  exact Or.inr (Or.inr ⟨i, hi, by ring⟩)

/-- At the bottom the piece of a generator is as wide as it has lower ends. -/
theorem width_genBlock_zero (g : DottedTLGen) : (genBlock g).width 0 0 = g.dom := by
  obtain ⟨ε, hε, h⟩ := (genBlock g).exists_collar
  rw [((h 0 0).1 hε).1, dom_genBlock]

/-- At the top the piece of a generator is as wide as it has upper ends. -/
theorem width_genBlock_one (g : DottedTLGen) : (genBlock g).width 0 1 = g.cod := by
  obtain ⟨ε, hε, h⟩ := (genBlock g).exists_collar
  rw [((h 0 1).2 (by linarith)).1, cod_genBlock]

/-- The width of the piece of a generator depends continuously on the level. -/
theorem continuous_width_genBlock (g : DottedTLGen) : Continuous ((genBlock g).width 0) :=
  (genBlock g).contDiff_width.continuous.comp (Continuous.prodMk_right 0)

/-- A dot on a strand commutes with a surface through which the strand runs. -/
theorem dot_comm {n m : ℕ} (V : DottedSurface (roundCurve n) (roundCurve m)) {i j : ℕ} (hi : i < n)
    (hj : j < m) {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = i + 1) (h1 : f 1 = j + 1)
    (hV : ∀ t, (((f t : ℝ) : ℂ), t) ∈ V.carrier) (hd : ∀ t, (((f t : ℝ) : ℂ), t) ∉ V.dots) :
    comp _ _ _ (cls k (dottedCylinder (roundCurve n) ((i + 1 : ℝ) : ℂ) (mem_circles hi)))
        (cls k V) =
      comp _ _ _ (cls k V)
        (cls k (dottedCylinder (roundCurve m) ((j + 1 : ℝ) : ℂ) (mem_circles hj))) := by
  have hp : (((f (1 / 2) : ℝ) : ℂ), (1 / 2 : ℝ)) ∈ V.carrier ∩ univ ×ˢ Ioo 0 1 :=
    ⟨hV _, mem_univ _, by norm_num, by norm_num⟩
  rw [comp_dottedCylinder_left V _ hp (hd _), comp_dottedCylinder_right V _ hp (hd _)]
  · rw [← h1]
    exact joinedIn_graph hf fun u _ => hV u
  · rw [← h0]
    exact joinedIn_graph hf fun u _ => hV u

/-- The dot of a generator lies over the circle of its strand. -/
theorem fst_of_mem_dots {g : DottedTLGen} {a b n m : ℕ} {hn : a + g.dom + b = n}
    {hm : a + g.cod + b = m} {q : ℂ × ℝ} (hq : q ∈ (genSurface g a b hn hm).dots) :
    g = .dot ∧ q.1 = ((a + 1 : ℝ) : ℂ) := by
  rcases g with _ | _ | _
  · obtain rfl | hq := hq
    exacts [⟨rfl, rfl⟩, absurd hq (notMem_empty q)]
  exacts [absurd hq (notMem_empty q), absurd hq (notMem_empty q)]

/-- **The interchange law for the generators.** -/
theorem genMor_comm (g g' : DottedTLGen) (p q r : ℕ) {n m m' l : ℕ}
    (hn : p + g.dom + (q + g'.dom + r) = n) (hm : p + g.cod + (q + g'.dom + r) = m)
    (hn' : p + g.dom + q + g'.dom + r = n) (hm' : p + g.dom + q + g'.cod + r = m')
    (hm₂ : p + g.cod + q + g'.dom + r = m) (hl : p + g.cod + q + g'.cod + r = l)
    (hm₃ : p + g.dom + (q + g'.cod + r) = m') (hl' : p + g.cod + (q + g'.cod + r) = l) :
    comp _ _ _ (genMor k g p (q + g'.dom + r) hn hm) (genMor k g' (p + g.cod + q) r hm₂ hl) =
      comp _ _ _ (genMor k g' (p + g.dom + q) r hn' hm')
        (genMor k g p (q + g'.cod + r) hm₃ hl') := by
  by_cases hg : g = .dot
  · -- the dot runs along a strand on the left
    subst hg
    obtain rfl : n = m := hn.symm.trans hm
    obtain rfl : l = m' := hl'.symm.trans hm₃
    have hpn : p < n := by
      have : p + 1 + (q + g'.dom + r) = n := hn
      omega
    have hpl : p < l := by
      have : p + 1 + (q + g'.cod + r) = l := hl'
      omega
    rw [genMor, genMor, genMor, genMor, genSurface_dot _ _ _ _ hpn, genSurface_dot _ _ _ _ hpl]
    refine dot_comm _ hpn hpl (f := fun _ => p + 1) continuous_const rfl rfl
      (fun t => mem_genSurface_left (show p < p + 1 + q by omega) t) fun t ht => ?_
    have h := Complex.ofReal_injective (fst_of_mem_dots ht).2
    have h2 : (p : ℝ) = (p + 1 + q : ℕ) := add_right_cancel h
    have h3 : p = p + 1 + q := by exact_mod_cast h2
    omega
  by_cases hg' : g' = .dot
  · -- the dot runs along a strand on the right
    subst hg'
    obtain rfl : m = l := hm₂.symm.trans hl
    obtain rfl : n = m' := hn'.symm.trans hm'
    have hpm : p + g.cod + q < m := by
      have : p + g.cod + q + 1 + r = m := hm₂
      omega
    have hpn : p + g.dom + q < n := by
      have : p + g.dom + q + 1 + r = n := hn'
      omega
    rw [genMor, genMor, genMor, genMor, genSurface_dot _ _ _ _ hpm, genSurface_dot _ _ _ _ hpn]
    refine (dot_comm _ hpn hpm (f := fun t => p + (genBlock g).width 0 t + q + 1)
      (by have := continuous_width_genBlock g; fun_prop) ?_ ?_
      (fun t => mem_genSurface_right (show q < q + 1 + r by omega) t) fun t ht => ?_).symm
    · rw [width_genBlock_zero]
      push_cast
      rfl
    · rw [width_genBlock_one]
      push_cast
      rfl
    · exact hg (fst_of_mem_dots ht).1
  rw [genMor, genMor, genMor, genMor, genSurface_eq hg, genSurface_eq hg, genSurface_eq hg',
    genSurface_eq hg']
  have e := dom_genBlock g
  have e' := dom_genBlock g'
  have f := cod_genBlock g
  have f' := cod_genBlock g'
  have := comp_layer_comm (k := k) (genBlock g) (genBlock g') p q r (n := n) (m := m) (m' := m')
    (l := l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [e, e', f, f'] at this
  exact this

/-- **The first zigzag.** -/
theorem genMor_zigzag (a b : ℕ) {n m : ℕ} (h₁ : a + DottedTLGen.cup.dom + (1 + b) = n)
    (h₂ : a + DottedTLGen.cup.cod + (1 + b) = m) (h₃ : a + 1 + DottedTLGen.cap.dom + b = m)
    (h₄ : a + 1 + DottedTLGen.cap.cod + b = n) :
    comp _ _ _ (genMor k .cup a (1 + b) h₁ h₂) (genMor k .cap (a + 1) b h₃ h₄) =
      cls k (cylinder (roundCurve n)) :=
  comp_cup_cap a b h₁ h₂ h₃ h₄

/-- **The second zigzag.** -/
theorem genMor_zigzag' (a b : ℕ) {n m : ℕ} (h₁ : a + 1 + DottedTLGen.cup.dom + b = n)
    (h₂ : a + 1 + DottedTLGen.cup.cod + b = m) (h₃ : a + DottedTLGen.cap.dom + (1 + b) = m)
    (h₄ : a + DottedTLGen.cap.cod + (1 + b) = n) :
    comp _ _ _ (genMor k .cup (a + 1) b h₁ h₂) (genMor k .cap a (1 + b) h₃ h₄) =
      cls k (cylinder (roundCurve n)) :=
  comp_cup_cap' a b h₁ h₂ h₃ h₄

/-- **Two dots on a strand vanish.** -/
theorem genMor_dotSq (a b : ℕ) {n : ℕ} (h₁ : a + DottedTLGen.dot.dom + b = n)
    (h₂ : a + DottedTLGen.dot.cod + b = n) :
    comp _ _ _ (genMor k .dot a b h₁ h₂) (genMor k .dot a b h₁ h₂) = 0 := by
  have ha : a < n := by
    have : a + 1 + b = n := h₁
    omega
  rw [genMor, genSurface_dot _ _ _ _ ha]
  have hz := mem_circles ha
  have hp : (((a + 1 : ℝ) : ℂ), (1 / 4 : ℝ)) ∈
      (dottedCylinder (roundCurve n) ((a + 1 : ℝ) : ℂ) hz).carrier ∩ univ ×ˢ Ioo 0 1 :=
    ⟨⟨hz, mem_univ _⟩, mem_univ _, by norm_num, by norm_num⟩
  have hne : (((a + 1 : ℝ) : ℂ), (1 / 4 : ℝ)) ≠ (((a + 1 : ℝ) : ℂ), (1 / 2 : ℝ)) := fun h => by
    have := congrArg Prod.snd h
    norm_num at this
  rw [comp_dottedCylinder_left _ hz hp (fun h => ?_)
    (joinedIn_vertical fun _ _ => ⟨hz, mem_univ _⟩)]
  · exact cls_eq_zero_of_joinedIn (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _)) hne
      (joinedIn_vertical fun _ _ => ⟨hz, mem_univ _⟩)
  · obtain h | h := h
    exacts [hne h, h]

/-- The two ends of a turning strand are joined. -/
theorem joinedIn_cup {a b n m : ℕ} {hn : a + DottedTLGen.cup.dom + b = n}
    {hm : a + DottedTLGen.cup.cod + b = m} :
    JoinedIn (genSurface .cup a b hn hm).carrier (((a + 1 : ℝ) : ℂ), 1)
      (((a + 1 + 1 : ℝ) : ℂ), 1) := by
  have hmem : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ u ∈ uIcc (1 : ℝ) (1 / 2),
      (((a + cupWidth u + 1 / 2 + σ * √(cupSq u) : ℝ) : ℂ), u) ∈
        (genSurface .cup a b hn hm).carrier := by
    intro σ hσ u hu
    rw [uIcc_of_ge (by norm_num)] at hu
    have h0 : 0 ≤ cupSq u := by
      rcases hu.1.eq_or_lt with h | h
      · rw [← h, cupSq_of_le (by norm_num)]
        norm_num
      · exact (cupSq_pos h).le
    have h1 : √(cupSq u) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [cupSq_le u]
    have h2 : |σ * √(cupSq u)| ≤ 1 / 2 := by
      have hσ1 : |σ| = 1 := by
        rw [← sq_eq_sq₀ (abs_nonneg σ) zero_le_one, sq_abs, hσ, one_pow]
      rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hσ1, one_mul]
    have h3 := abs_le.1 h2
    have h4 : cupWidth u = 1 := cupWidth_of_ge (by linarith [hu.1])
    rw [carrier_genSurface, genPicture, mem_surface_picture (by rw [h4]; nlinarith [h3.1]),
      mem_slice_layer]
    refine Or.inr (Or.inl ?_)
    show ((a : ℝ) + cupWidth u + 1 / 2 + σ * √(cupSq u) - 1 / 2 - a - cupWidth u) ^ 2 - cupSq u = 0
    have h5 := Real.sq_sqrt h0
    linear_combination (√(cupSq u)) ^ 2 * hσ + h5
  have hc : ∀ σ : ℝ, Continuous fun u => a + cupWidth u + 1 / 2 + σ * √(cupSq u) := fun σ => by
    have h1 := contDiff_cupWidth.continuous
    have h2 := contDiff_cupSq.continuous
    fun_prop
  have h1 := joinedIn_graph (hc (-1)) (hmem (-1) (by norm_num))
  have h2 := joinedIn_graph (hc 1) (hmem 1 (by norm_num))
  have e1 : √(cupSq 1) = 1 / 2 := by
    rw [cupSq_of_ge (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have e2 : √(cupSq (1 / 2)) = 0 := by
    rw [cupSq_of_le (by norm_num)]
    norm_num
  have e3 : cupWidth 1 = 1 := cupWidth_of_ge (by norm_num)
  simp only [e1, e2, e3, mul_zero, add_zero] at h1 h2
  rw [show (a : ℝ) + 1 + 1 / 2 + -1 * (1 / 2) = a + 1 by ring] at h1
  rw [show (a : ℝ) + 1 + 1 / 2 + 1 * (1 / 2) = a + 1 + 1 by ring] at h2
  exact h1.trans h2.symm

/-- The two ends of a strand that turns down are joined. -/
theorem joinedIn_cap {a b n m : ℕ} {hn : a + DottedTLGen.cap.dom + b = n}
    {hm : a + DottedTLGen.cap.cod + b = m} :
    JoinedIn (genSurface .cap a b hn hm).carrier (((a + 1 : ℝ) : ℂ), 0)
      (((a + 1 + 1 : ℝ) : ℂ), 0) := by
  have hn' : a + DottedTLGen.cup.dom + b = m := hm
  have hm' : a + DottedTLGen.cup.cod + b = n := hn
  have h := (joinedIn_cup (hn := hn') (hm := hm')).map_continuousOn
    (f := fun q : ℂ × ℝ => (q.1, 1 - q.2)) (by fun_prop)
  rw [sub_self] at h
  refine h.mono ?_
  rintro _ ⟨q, hq, rfl⟩
  have h1 := (sameSlice_cap (1 - q.2)).layer a b
  rw [sub_sub_cancel] at h1
  show ‖q.1‖ - 1 / 2 ∈ slice (layer a cap b) 0 (1 - q.2)
  rw [h1.2]
  exact hq

/-- **A dot slides along a cap.** -/
theorem genMor_dotCap (a b : ℕ) {n m : ℕ} (h₁ : a + DottedTLGen.dot.dom + (1 + b) = n)
    (h₁' : a + DottedTLGen.dot.cod + (1 + b) = n) (h₂ : a + 1 + DottedTLGen.dot.dom + b = n)
    (h₂' : a + 1 + DottedTLGen.dot.cod + b = n) (h₃ : a + DottedTLGen.cap.dom + b = n)
    (h₄ : a + DottedTLGen.cap.cod + b = m) :
    comp _ _ _ (genMor k .dot a (1 + b) h₁ h₁') (genMor k .cap a b h₃ h₄) =
      comp _ _ _ (genMor k .dot (a + 1) b h₂ h₂') (genMor k .cap a b h₃ h₄) := by
  have h : a + 1 + 1 + b = n := h₂
  have ha : a < n := by omega
  have ha' : a + 1 < n := by omega
  rw [genMor, genMor, genMor, genSurface_dot _ _ _ _ ha, genSurface_dot _ _ _ _ ha']
  refine comp_dottedCylinder_left_congr _ _ _ ?_
  push_cast
  exact_mod_cast joinedIn_cap

/-- **A dot slides along a cup.** -/
theorem genMor_dotCup (a b : ℕ) {n m : ℕ} (h₁ : a + DottedTLGen.dot.dom + (1 + b) = m)
    (h₁' : a + DottedTLGen.dot.cod + (1 + b) = m) (h₂ : a + 1 + DottedTLGen.dot.dom + b = m)
    (h₂' : a + 1 + DottedTLGen.dot.cod + b = m) (h₃ : a + DottedTLGen.cup.dom + b = n)
    (h₄ : a + DottedTLGen.cup.cod + b = m) :
    comp _ _ _ (genMor k .cup a b h₃ h₄) (genMor k .dot a (1 + b) h₁ h₁') =
      comp _ _ _ (genMor k .cup a b h₃ h₄) (genMor k .dot (a + 1) b h₂ h₂') := by
  have h : a + 1 + 1 + b = m := h₂
  have ha : a < m := by omega
  have ha' : a + 1 < m := by omega
  rw [genMor, genMor, genMor, genSurface_dot _ _ _ _ ha, genSurface_dot _ _ _ _ ha']
  refine comp_dottedCylinder_right_congr _ _ _ ?_
  push_cast
  exact_mod_cast joinedIn_cup

end FurtherNotions.AnnularCobordism
