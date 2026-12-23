/-
Sums over the sides of a triangulated sheet.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.EdgeCancel
import Canon.Lemmas.FurtherTheory.RegionGleam.FineTriangulation

/-!
# Sums over the sides of triangles

Quantities on the sides of triangles that cancel across every side have sum zero over all
triangles; triangles with a common side lie on its two sides in a chart, and the part of a
triangle next to a side meets the boundary only in boundary ends of that side.

## Main results

* `FurtherTheory.RegionGleam.exists_sum_sides_eq`: regrouping by sides.
* `FurtherTheory.RegionGleam.sum_triangles_eq_zero`: cancellation.
* `FurtherTheory.RegionGleam.paramDet_mul_neg`: the two sides.
* `FurtherTheory.RegionGleam.sidePart_inter_boundary`: the part next to a side.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- **Regrouping by sides.**  The total over the triangles is the total over their sides, where
the value of a side is the sum of its values in the one or two triangles at it. -/
theorem exists_sum_sides_eq {V : Type*} [DecidableEq V] {T : Finset (Finset V)}
    (hT : ∀ t ∈ T, t.card = 3) {Φ : V → V → V → ℝ} {Ψ : Finset V → ℝ} {A : Finset V → ℝ → Prop}
    (hsym : ∀ v w x, Φ v w x = Φ w v x)
    (hΨ : ∀ v w x, ({v, w, x} : Finset V) ∈ T → v ≠ w → w ≠ x → x ≠ v →
      Ψ {v, w, x} = Φ v w x + Φ w x v + Φ x v w)
    (hside : ∀ v w x, ({v, w, x} : Finset V) ∈ T → v ≠ w → w ≠ x → x ≠ v →
      (T.filter fun t => v ∈ t ∧ w ∈ t) = {{v, w, x}} ∧ A {v, w} (Φ v w x) ∨
        ∃ y, y ≠ x ∧ y ≠ v ∧ y ≠ w ∧
          (T.filter fun t => v ∈ t ∧ w ∈ t) = {{v, w, x}, {v, w, y}} ∧
          A {v, w} (Φ v w x + Φ v w y)) :
    ∃ G : Finset V → ℝ, (∀ e ∈ T.biUnion fun t => t.powersetCard 2, A e (G e)) ∧
      ∑ t ∈ T, Ψ t = ∑ e ∈ T.biUnion fun t => t.powersetCard 2, G e := by
  classical
  let φ : Finset V → Finset V → ℝ := fun t e =>
    (1 / 2 : ℝ) * ∑ v ∈ e, ∑ w ∈ e.erase v, ∑ x ∈ t \ e, Φ v w x
  have hφ : ∀ v w x, v ≠ w → w ≠ x → x ≠ v → φ {v, w, x} {v, w} = Φ v w x :=
    fun v w x h1 h2 h3 => by
    have e1 : ({v, w} : Finset V).erase v = {w} := by
      ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, rfl | rfl⟩ <;> [exact absurd rfl hz; rfl]
      · rintro rfl; exact ⟨h1.symm, Or.inr rfl⟩
    have e2 : ({v, w} : Finset V).erase w = {v} := by
      ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, rfl | rfl⟩ <;> [rfl; exact absurd rfl hz]
      · rintro rfl; exact ⟨h1, Or.inl rfl⟩
    have e3 : ({v, w, x} : Finset V) \ {v, w} = {x} := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩ <;> simp_all
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), fun h => h.elim h3 (fun h => h2 h.symm)⟩
    simp only [φ]
    rw [Finset.sum_pair h1, e1, e2, e3]
    simp only [Finset.sum_singleton, ← hsym v w x]
    ring
  have hΨsum : ∀ t ∈ T, Ψ t = ∑ e ∈ t.powersetCard 2, φ t e := fun t ht => by
    obtain ⟨v, w, x, h1, h2, h3, rfl⟩ := Finset.card_eq_three.1 (hT t ht)
    have hp : ({v, w, x} : Finset V).powersetCard 2 = {{v, w}, {w, x}, {x, v}} := by
      ext e
      simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hc⟩
        obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hc
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
          Finset.mem_singleton] at hsub
        obtain ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ := hsub <;>
          simp_all [Finset.pair_comm]
      · rintro (rfl | rfl | rfl)
        · exact ⟨by intro z; simp; tauto, Finset.card_pair h1⟩
        · exact ⟨by intro z; simp; tauto, Finset.card_pair h3⟩
        · exact ⟨by intro z; simp; tauto, Finset.card_pair h2.symm⟩
    have n1 : ({v, w} : Finset V) ≠ {w, x} := fun e => by
      have : v ∈ ({w, x} : Finset V) := e ▸ Finset.mem_insert_self v _
      simp [h1, h2] at this
    have n2 : ({v, w} : Finset V) ≠ {x, v} := fun e => by
      have : w ∈ ({x, v} : Finset V) := e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
      simp [h1.symm, h3] at this
    have n3 : ({w, x} : Finset V) ≠ {x, v} := fun e => by
      have : w ∈ ({x, v} : Finset V) := e ▸ Finset.mem_insert_self w _
      simp [h1.symm, h3] at this
    rw [hp, Finset.sum_insert (by simp [n1, n2]), Finset.sum_pair n3,
      hΨ v w x ht h1 h3 h2.symm, hφ v w x h1 h3 h2.symm,
      show ({v, w, x} : Finset V) = {w, x, v} by ext z; simp; tauto, hφ w x v h3 h2.symm h1,
      show ({w, x, v} : Finset V) = {x, v, w} by ext z; simp; tauto, hφ x v w h2.symm h1 h3]
    ring
  rw [Finset.sum_congr rfl hΨsum, Finset.sum_comm' (t' := T.biUnion fun t => t.powersetCard 2)
    (s' := fun e => T.filter fun t => e ⊆ t ∧ e.card = 2) fun t e => by
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨ht, he⟩ => ⟨⟨ht, he⟩, t, ht, he⟩, fun ⟨⟨ht, he⟩, _⟩ => ⟨ht, he⟩⟩]
  refine ⟨_, fun e he => ?_, rfl⟩
  obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.1 he
  obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.1 he
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hc
  obtain ⟨x, hx⟩ : ∃ x, t \ {v, w} = {x} := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset hsub, hT t ht, hc])
  have hxt : x ∈ t \ {v, w} := hx ▸ Finset.mem_singleton_self x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hxt
  have ht3 : t = {v, w, x} := by
    rw [← Finset.union_sdiff_of_subset hsub, hx]
    ext z; simp
  subst ht3
  have hfil : (T.filter fun t => ({v, w} : Finset V) ⊆ t ∧ ({v, w} : Finset V).card = 2) =
      T.filter fun t => v ∈ t ∧ w ∈ t := Finset.filter_congr fun t _ => by
    simp [Finset.insert_subset_iff, hvw]
  rw [hfil]
  rcases hside v w x ht hvw (Ne.symm hxt.2.2) hxt.2.1 with ⟨he, h0⟩ | ⟨y, hyx, hyv, hyw, he, h0⟩
  · rw [he, Finset.sum_singleton, hφ v w x hvw (Ne.symm hxt.2.2) hxt.2.1]
    exact h0
  · have hne : ({v, w, x} : Finset V) ≠ {v, w, y} := fun e => by
      have : y ∈ ({v, w, x} : Finset V) := e ▸ by simp
      simp [hyv, hyw, hyx] at this
    rw [he, Finset.sum_pair hne, hφ v w x hvw (Ne.symm hxt.2.2) hxt.2.1,
      hφ v w y hvw hyw.symm hyv]
    exact h0

/-- **Cancellation.**  If the values on the sides of triangles cancel across every side, and
vanish on sides of one triangle only, the total is zero. -/
theorem sum_triangles_eq_zero {V : Type*} [DecidableEq V] {T : Finset (Finset V)}
    (hT : ∀ t ∈ T, t.card = 3) {Φ : V → V → V → ℝ} {Ψ : Finset V → ℝ}
    (hsym : ∀ v w x, Φ v w x = Φ w v x)
    (hΨ : ∀ v w x, ({v, w, x} : Finset V) ∈ T → v ≠ w → w ≠ x → x ≠ v →
      Ψ {v, w, x} = Φ v w x + Φ w x v + Φ x v w)
    (hside : ∀ v w x, ({v, w, x} : Finset V) ∈ T → v ≠ w → w ≠ x → x ≠ v →
      (T.filter fun t => v ∈ t ∧ w ∈ t) = {{v, w, x}} ∧ Φ v w x = 0 ∨
        ∃ y, y ≠ x ∧ y ≠ v ∧ y ≠ w ∧
          (T.filter fun t => v ∈ t ∧ w ∈ t) = {{v, w, x}, {v, w, y}} ∧
          Φ v w x + Φ v w y = 0) :
    ∑ t ∈ T, Ψ t = 0 := by
  obtain ⟨G, hG, he⟩ := exists_sum_sides_eq hT (A := fun _ r => r = 0) hsym hΨ hside
  rw [he, Finset.sum_eq_zero hG]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E}
  {C K : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N : Set (Fin k → ℝ)} {v w x x' : Fin k → ℝ}

omit [DecidableEq E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- The corners of a triangle of a complex are affinely independent. -/
theorem affineIndependent_triangle (ht : ({v, w, x} : Finset (Fin k → ℝ)) ∈ K.faces)
    (h1 : v ≠ w) (h2 : w ≠ x) (h3 : x ≠ v) : AffineIndependent ℝ ![v, w, x] := by
  have hinj : Function.Injective ![v, w, x] := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all
  exact (K.indep ht).comp_embedding
    ⟨fun i => ⟨![v, w, x] i, by fin_cases i <;> simp⟩, fun i j e =>
      hinj (congrArg Subtype.val e)⟩

omit [DecidableEq E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- The points of a triangle as combinations. -/
theorem exists_weights {z : Fin k → ℝ} (hz : z ∈ convexHull ℝ {v, w, x}) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • v + β • w + γ • x := by
  refine convexHull_min (t := {z | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
    z = α • v + β • w + γ • x}) ?_ ?_ hz
  · rintro z (rfl | rfl | rfl)
    · exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩
  · rintro p ⟨a, b, c, ha, hb, hc, he, rfl⟩ q ⟨a', b', c', ha', hb', hc', he', rfl⟩ s t hs ht hst
    exact ⟨s * a + t * a', s * b + t * b', s * c + t * c', by positivity, by positivity,
      by positivity, by linear_combination s * he + t * he' + hst, by module⟩

omit [DecidableEq E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- A point of a boundary meeting a face is spanned by its boundary corners. -/
theorem mem_convexHull_boundary_corners {t : Finset (Fin k → ℝ)} (ht : t ∈ K.faces)
    {z : Fin k → ℝ} (hz : z ∈ convexHull ℝ (t : Set (Fin k → ℝ)))
    (hzB : z ∈ (K.boundary 2).space) :
    z ∈ convexHull ℝ {y | y ∈ t ∧ y ∈ (K.boundary 2).space} := by
  obtain ⟨b, hb, hzb⟩ := mem_space_iff.1 hzB
  have hsub : ((t : Set (Fin k → ℝ)) ∩ b) ⊆ {y | y ∈ t ∧ y ∈ (K.boundary 2).space} := fun y hy =>
    ⟨hy.1, mem_space_iff.2 ⟨b, hb, subset_convexHull ℝ _ hy.2⟩⟩
  exact convexHull_mono hsub (K.inter_subset_convexHull ht hb.1 ⟨hz, hzb⟩)

omit [DecidableEq E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- The part of a triangle next to a side meets the boundary only in boundary ends of the
side. -/
theorem sidePart_inter_boundary (ht : ({v, w, x} : Finset (Fin k → ℝ)) ∈ K.faces)
    (h1 : v ≠ w) (h2 : w ≠ x) (h3 : x ≠ v) (hw : w ∉ (K.boundary 2).space) :
    sidePart v w x ∩ (K.boundary 2).space ⊆ {v} ∧
      (v ∉ (K.boundary 2).space → Disjoint (sidePart v w x) (K.boundary 2).space) := by
  have hind := affineIndependent_triangle ht h1 h2 h3
  have key : ∀ z ∈ sidePart v w x, z ∈ (K.boundary 2).space →
      z = v ∧ v ∈ (K.boundary 2).space := fun z hz hzB => by
    have hzt : z ∈ convexHull ℝ (({v, w, x} : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
      simpa using sidePart_subset hz
    have hmem := mem_convexHull_boundary_corners ht hzt hzB
    obtain ⟨α, β, γ, ha, hb, hg, hsum, he⟩ := exists_weights hz
    have hsub : {y | y ∈ ({v, w, x} : Finset (Fin k → ℝ)) ∧ y ∈ (K.boundary 2).space} ⊆
        ({v, x, x} : Set (Fin k → ℝ)) := fun y ⟨hy, hyB⟩ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simp
      · exact absurd hyB hw
      · simp
    obtain ⟨p, q, q', hp, hq, hq', hsum', he'⟩ := exists_weights (convexHull_mono hsub hmem)
    have h := (affineIndependent_iff.1 hind) Finset.univ
      ![α + γ / 3 - p, β + γ / 3, γ / 3 - (q + q')] (by simp [Fin.sum_univ_three]; linarith)
      (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have : α • v + β • w + γ • ((1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w + (1 / 3 : ℝ) • x) -
            (p • v + q • x + q' • x) = 0 := by rw [← he, ← he', sub_self]
        rw [← this]
        module)
    have hw0 : β + γ / 3 = 0 := by simpa using h 1 (Finset.mem_univ _)
    have hg0 : γ = 0 := by linarith
    have hb0 : β = 0 := by linarith
    have ha1 : α = 1 := by linarith
    have hzv : z = v := by simp [he, hg0, hb0, ha1]
    exact ⟨hzv, hzv ▸ hzB⟩
  exact ⟨fun z hz => (key z hz.1 hz.2).1,
    fun hv => disjoint_left.2 fun z hz hzB => hv (key z hz hzB).2⟩

/-- **The two sides.**  In a chart two triangles with a common side have opposite signs. -/
theorem paramDet_mul_neg (hc : IsSheetChart ω X C f g κ O N)
    (ht : ({v, w, x} : Finset (Fin k → ℝ)) ∈ K.faces)
    (ht' : ({v, w, x'} : Finset (Fin k → ℝ)) ∈ K.faces)
    (h1 : v ≠ w) (h2 : w ≠ x) (h3 : x ≠ v) (h2' : w ≠ x') (h3' : x' ≠ v) (hne : x ≠ x')
    (hsub : convexHull ℝ {v, w, x} ⊆ N) (hsub' : convexHull ℝ {v, w, x'} ⊆ N)
    {a a' : (Fin k → ℝ) →ᴬ[ℝ] ℂ} (ha : EqOn (sheetParam g f) a (convexHull ℝ {v, w, x}))
    (ha' : EqOn (sheetParam g f) a' (convexHull ℝ {v, w, x'})) :
    paramDet g f v w x * paramDet g f v w x' < 0 := by
  classical
  have hmem : ∀ {y}, v ∈ convexHull ℝ ({v, w, y} : Set (Fin k → ℝ)) ∧
      w ∈ convexHull ℝ ({v, w, y} : Set (Fin k → ℝ)) ∧
        y ∈ convexHull ℝ ({v, w, y} : Set (Fin k → ℝ)) :=
    ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp),
      subset_convexHull ℝ _ (by simp)⟩
  have himg : ∀ {y} {a : (Fin k → ℝ) →ᴬ[ℝ] ℂ}, EqOn (sheetParam g f) a (convexHull ℝ {v, w, y}) →
      sheetParam g f '' convexHull ℝ {v, w, y} =
        convexHull ℝ {sheetParam g f v, sheetParam g f w, sheetParam g f y} := fun {y a} ha => by
    rw [image_congr ha, show (a : (Fin k → ℝ) → ℂ) = (a : (Fin k → ℝ) →ᵃ[ℝ] ℂ) from rfl,
      AffineMap.image_convexHull, image_insert_eq, image_insert_eq, image_singleton]
    simp [← ha hmem.1, ← ha hmem.2.1, ← ha hmem.2.2]
  have hdet : ∀ {y} {a : (Fin k → ℝ) →ᴬ[ℝ] ℂ}, AffineIndependent ℝ ![v, w, y] →
      convexHull ℝ {v, w, y} ⊆ N → EqOn (sheetParam g f) a (convexHull ℝ {v, w, y}) →
      paramDet g f v w y ≠ 0 := fun {y a} hy hs ha => by
    rw [paramDet, ha hmem.1, ha hmem.2.1, ha hmem.2.2]
    exact Complex.triangleDet_ne_zero_of_injOn (a := (a : (Fin k → ℝ) →ᵃ[ℝ] ℂ)) hy
      ((hc.injOn_param.mono hs).congr ha)
  refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) (mul_ne_zero
    (hdet (affineIndependent_triangle ht h1 h2 h3) hsub ha)
    (hdet (affineIndependent_triangle ht' h1 h2' h3') hsub' ha'))
  obtain ⟨p, hp, hp', hp0⟩ := Complex.exists_mem_both_triangles hpos
  rw [← himg ha] at hp
  rw [← himg ha'] at hp'
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨z', hz', e⟩ := hp'
  obtain rfl : z' = z := hc.injOn_param (hsub' hz') (hsub hz) e
  have hzz := K.inter_subset_convexHull ht ht' ⟨by simpa using hz, by simpa using hz'⟩
  have hzs : z' ∈ segment ℝ v w := by
    rw [← convexHull_pair]
    refine convexHull_mono ?_ hzz
    intro y hy
    simp only [mem_inter_iff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hy ⊢
    rcases hy with ⟨rfl | rfl | rfl, h'⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases h' with h' | h' | h'
      · exact absurd h' h3
      · exact absurd h' h2.symm
      · exact absurd h' hne
  rw [segment_eq_image_lineMap] at hzs
  obtain ⟨t, -, rfl⟩ := hzs
  apply hp0
  rw [ha hz, ha hmem.1, ha hmem.2.1]
  have e' : a (AffineMap.lineMap v w t) = AffineMap.lineMap (a v) (a w) t :=
    (a : (Fin k → ℝ) →ᵃ[ℝ] ℂ).apply_lineMap v w t
  rw [e']
  exact Complex.triangleDet_lineMap _ _ _

end FurtherTheory.RegionGleam

end
