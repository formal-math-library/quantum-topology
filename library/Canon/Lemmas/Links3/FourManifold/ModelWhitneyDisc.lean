/-
Whitney discs of the model surfaces with further sheets.
-/
import Canon.Lemmas.TopologicalFour.Immersion.WhitneyModel
import Canon.TopologicalFour.Immersion.WhitneyDisc

/-!
# The model Whitney disc with further sheets

The plane and the bent plane of the Whitney model have a Whitney disc.  It remains one when the
plane is given a second sheet far out, which may pass through the disc or be the bent plane.

## Main definitions and results

* `Published3.FourManifold.modelWhitneyDisc f k c hf hk`: the Whitney disc.
* `Published3.FourManifold.twoSurfaces g`: the bent plane and the plane with a second sheet `g`.
* `Published3.FourManifold.encard_sheetsAt_le`: the number of sheets in a point of the disc.
-/

open Set TopologicalFour TopologicalFour.Whitney
open scoped ContDiff Manifold

noncomputable section

namespace Published3.FourManifold

/-- The Whitney disc of a surface `f` that agrees with the plane of the model over `t < 2`, and a
surface `k` that agrees with the bent plane over `-2 < t`, up to the translation by `c`. -/
def modelWhitneyDisc (f k : ℝ × ℝ → Space) (c : ℝ) (hf : ∀ a : ℝ × ℝ, a.1 < 2 → f a = sheet a)
    (hk : ∀ b : ℝ × ℝ, -2 < b.1 → k (b.1 + c, b.2) = bowl (-1) b) :
    WhitneyDisc 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) f k
      ((1, 0), (1 + c, 0)) ((-1, 0), (-1 + c, 0)) where
  toFun := id
  domain := univ
  stripA := OpenPartialHomeomorph.ofSet {a | a.1 < 2} (isOpen_lt continuous_fst continuous_const)
  stripB := (Homeomorph.addRight ((c, 0) : ℝ × ℝ)).toOpenPartialHomeomorph.restrOpen {b | -2 < b.1}
    (isOpen_lt continuous_const continuous_fst)
  isOpen_domain := isOpen_univ
  bigon_subset _ _ _ _ := mem_univ _
  isLocalDiffeomorphAt z _ := (Diffeomorph.refl 𝓘(ℝ, Space) Space ∞).isLocalDiffeomorph z
  exists_injOn := ⟨univ, isOpen_univ, fun _ _ => ⟨mem_univ _, mem_univ _⟩,
    Function.injective_id.injOn⟩
  contMDiffOn_stripA := contMDiffOn_id
  contMDiffOn_stripA_symm := contMDiffOn_id
  contMDiffOn_stripB := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  contMDiffOn_stripB_symm := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  arcA_subset t ht := ht.2.trans_lt one_lt_two
  arcB_subset t ht := ⟨mem_univ _, (by norm_num : (-2 : ℝ) < -1).trans_le ht.1⟩
  cornerA := ⟨rfl, rfl⟩
  cornerB := ⟨Prod.ext rfl (add_zero _), Prod.ext rfl (add_zero _)⟩
  eq_plane a ha := ⟨mem_univ _, hf a ha⟩
  eq_bentPlane b hb := ⟨mem_univ _, (congrArg k
    (show (b.1 + c, b.2 + 0) = (b.1 + c, b.2) by rw [add_zero])).trans
      ((hk b hb.2).trans (by simp [bowl, sub_eq_add_neg]))⟩

/-- The plane of the model with the second sheet `g` over `2 ≤ t`. -/
def withSheet (g : ℝ × ℝ → Space) (a : ℝ × ℝ) : Space := if a.1 < 2 then sheet a else g a

/-- Over `t < 2` it is the plane of the model. -/
theorem withSheet_of_lt (g : ℝ × ℝ → Space) (a : ℝ × ℝ) (ha : a.1 < 2) :
    withSheet g a = sheet a :=
  if_pos ha

/-- Over `2 ≤ t` it is the second sheet. -/
theorem withSheet_of_le (g : ℝ × ℝ → Space) {a : ℝ × ℝ} (ha : 2 ≤ a.1) : withSheet g a = g a :=
  if_neg ha.not_gt

/-- The differential of the second sheet. -/
theorem mfderiv_withSheet {g : ℝ × ℝ → Space} {g' : ℝ × ℝ →L[ℝ] Space} {a : ℝ × ℝ} (ha : 2 < a.1)
    (hg : HasFDerivAt g g' a) : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) (withSheet g) a = g' := by
  rw [mfderiv_eq_fderiv]
  refine (hg.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ha] with b hb
  exact withSheet_of_le g (le_of_lt hb)

/-- The plane of the disc. -/
def discInclusion : ℝ × ℝ →L[ℝ] Space :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The differential of the disc. -/
theorem mfderiv_disc (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) (fun z : ℝ × ℝ => (((z.1, 0, 0), z.2) : Space)) z =
      discInclusion := by
  rw [mfderiv_eq_fderiv]
  exact discInclusion.hasFDerivAt.fderiv

/-- The interior of the bigon. -/
theorem interior_bigon : interior {z : ℝ × ℝ | z.1 ^ 2 - 1 ≤ z.2 ∧ z.2 ≤ 0} =
    {z | z.1 ^ 2 - 1 < z.2 ∧ z.2 < 0} := by
  refine Subset.antisymm (fun z hz => ?_) (interior_maximal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
    ((isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
  have h : (fun r : ℝ => (z.1, r)) ⁻¹' interior {z : ℝ × ℝ | z.1 ^ 2 - 1 ≤ z.2 ∧ z.2 ≤ 0} ⊆
      interior (Icc (z.1 ^ 2 - 1) 0) :=
    interior_maximal (fun r hr => (interior_subset hr : (z.1, r) ∈ {z : ℝ × ℝ | _}))
      (isOpen_interior.preimage (by fun_prop))
  rw [interior_Icc] at h
  exact h (show z.2 ∈ _ from hz)

/-- The bent plane of the model and the plane with a second sheet `g`. -/
def twoSurfaces (g : ℝ × ℝ → Space) (i : Bool) : ℝ × ℝ → Space :=
  cond i (bowl (-1)) (withSheet g)

/-- Their Whitney disc. -/
def twoSurfacesDisc (g : ℝ × ℝ → Space) :
    WhitneyDisc 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) (twoSurfaces g false) (twoSurfaces g true)
      ((1, 0), (1 + 0, 0)) ((-1, 0), (-1 + 0, 0)) :=
  modelWhitneyDisc (withSheet g) (bowl (-1)) 0 (withSheet_of_lt g) fun b _ => by simp

/-- The bent plane with its parameters translated by `5`. -/
def bentSheet (a : ℝ × ℝ) : Space := bowl (-1) (a.1 - 5, a.2)

/-- The Whitney disc of the surface with both sheets. -/
def oneSurfaceDisc : WhitneyDisc 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) (withSheet bentSheet)
    (withSheet bentSheet) ((1, 0), (1 + 5, 0)) ((-1, 0), (-1 + 5, 0)) :=
  modelWhitneyDisc (withSheet bentSheet) (withSheet bentSheet) 5 (withSheet_of_lt _) fun b hb => by
    rw [withSheet_of_le _ (by simp only; linarith), bentSheet, add_sub_cancel_right]

/-- The sheets that pass through a point of the disc, of the disc and of surfaces with the points
`P`. -/
def sheetsAt {P : Type*} (F : P → Space) (S : Set (ℝ × ℝ)) (z : ℝ × ℝ) : Set (P ⊕ S) :=
  Sum.elim F (fun w => ((w.1.1, 0, 0), w.1.2)) ⁻¹' {((z.1, 0, 0), z.2)}

variable {P : Type*} {F : P → Space} {g : ℝ × ℝ → Space} {S : Set (ℝ × ℝ)} {z : ℝ × ℝ}

/-- The disc passes once through each of its points. -/
theorem inr_mem_sheetsAt {w : S} (h : Sum.inr w ∈ sheetsAt F S z) : (w : ℝ × ℝ) = z := by
  have h1 : (((w.1.1, 0, 0), w.1.2) : Space) = ((z.1, 0, 0), z.2) := h
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext h1.1.1 h1.2

/-- If no surface passes through a point, then only the disc does. -/
theorem encard_sheetsAt_eq_one (hz : z ∈ S) (h : ∀ s, F s ≠ ((z.1, 0, 0), z.2)) :
    (sheetsAt F S z).encard = 1 := by
  refine encard_eq_one.2 ⟨Sum.inr ⟨z, hz⟩, Subset.antisymm ?_ ?_⟩
  · rintro (s | w) hs
    · exact absurd hs (h s)
    · exact congrArg Sum.inr (Subtype.ext (inr_mem_sheetsAt hs))
  · rintro _ rfl
    rfl

/-- Let one point `a` of the surfaces lie over the first arc, one point `b` over the second arc and
one point `s₀` over the open disc.  Then no more sheets meet than there have to. -/
theorem encard_sheetsAt_le (hz : z ∈ S) (a b s₀ : P) (h : ∀ s, F s = ((z.1, 0, 0), z.2) →
    (z.2 = 0 ∧ s = a) ∨ (z.2 = z.1 ^ 2 - 1 ∧ s = b) ∨ (z.1 ^ 2 - 1 < z.2 ∧ z.2 < 0 ∧ s = s₀)) :
    (sheetsAt F S z).encard ≤ if z.1 ^ 2 = 1 then 3 else 2 := by
  have h2' : ∀ x y : P ⊕ S, ({x, y} : Set (P ⊕ S)).encard ≤ 2 := fun x y =>
    (encard_insert_le _ _).trans (by rw [encard_singleton, one_add_one_eq_two])
  have hw : ∀ w : S, Sum.inr w ∈ sheetsAt F S z → w = ⟨z, hz⟩ := fun w hw =>
    Subtype.ext (inr_mem_sheetsAt hw)
  have key : ∀ x : P, (∀ s, F s = ((z.1, 0, 0), z.2) → s = x) →
      (sheetsAt F S z).encard ≤ if z.1 ^ 2 = 1 then 3 else 2 := fun x hx => by
    refine ((encard_le_encard (t := {Sum.inl x, Sum.inr ⟨z, hz⟩}) ?_).trans (h2' _ _)).trans
      (by split_ifs <;> norm_num)
    rintro (s | w) hs
    · simp [hx s hs]
    · simp [hw w hs]
  by_cases h1 : z.2 = 0
  · by_cases h2 : z.2 = z.1 ^ 2 - 1
    · rw [if_pos (by linarith)]
      refine (encard_le_encard (t := {Sum.inl a, Sum.inl b, Sum.inr ⟨z, hz⟩}) ?_).trans
        ((encard_insert_le _ _).trans ((add_le_add_left (h2' _ _) 1).trans (by norm_num)))
      rintro (s | w) hs
      · rcases h s hs with hs | hs | hs
        · simp [hs.2]
        · simp [hs.2]
        · exact absurd hs.2.1 h1.not_lt
      · simp [hw w hs]
    · refine key a fun s hs => ?_
      rcases h s hs with hs | hs | hs
      exacts [hs.2, absurd hs.1 h2, absurd hs.2.1 h1.not_lt]
  · by_cases h2 : z.2 = z.1 ^ 2 - 1
    · refine key b fun s hs => ?_
      rcases h s hs with hs | hs | hs
      exacts [absurd hs.1 h1, hs.2, absurd hs.1 h2.symm.not_lt]
    · refine key s₀ fun s hs => ?_
      rcases h s hs with hs | hs | hs
      exacts [absurd hs.1 h1, absurd hs.1 h2, hs.2.2]

/-- The plane with a second sheet passes through the disc in the first arc and in that sheet. -/
theorem withSheet_eq {a : ℝ × ℝ} (h : withSheet g a = ((z.1, 0, 0), z.2)) :
    (z.2 = 0 ∧ a = (z.1, 0)) ∨ (2 ≤ a.1 ∧ g a = ((z.1, 0, 0), z.2)) := by
  rcases lt_or_ge a.1 2 with ha | ha
  · rw [withSheet_of_lt g a ha, sheet] at h
    simp only [Prod.mk.injEq] at h
    exact Or.inl ⟨h.2.symm, Prod.ext h.1.1 h.1.2.1⟩
  · exact Or.inr ⟨ha, withSheet_of_le g ha ▸ h⟩

/-- The bent plane passes through the disc in the second arc. -/
theorem bowl_eq {b : ℝ × ℝ} (h : bowl (-1) b = ((z.1, 0, 0), z.2)) :
    z.2 = z.1 ^ 2 - 1 ∧ b = (z.1, 0) := by
  simp only [bowl, Prod.mk.injEq] at h
  obtain ⟨⟨h2, -, h3⟩, h4⟩ := h
  exact ⟨by rw [← h4, h2]; ring, Prod.ext h2 h3⟩

/-- The two surfaces pass through the disc in the two arcs and in the second sheet. -/
theorem twoSurfaces_eq {s : Σ _ : Bool, ℝ × ℝ} (h : twoSurfaces g s.1 s.2 = ((z.1, 0, 0), z.2)) :
    (z.2 = 0 ∧ s = ⟨false, (z.1, 0)⟩) ∨ (z.2 = z.1 ^ 2 - 1 ∧ s = ⟨true, (z.1, 0)⟩) ∨
      ∃ a : ℝ × ℝ, 2 ≤ a.1 ∧ g a = ((z.1, 0, 0), z.2) ∧ s = ⟨false, a⟩ := by
  obtain ⟨_ | _, a⟩ := s
  · rcases withSheet_eq h with ⟨h0, rfl⟩ | ⟨ha, h0⟩
    exacts [.inl ⟨h0, rfl⟩, .inr (.inr ⟨a, ha, h0, rfl⟩)]
  · obtain ⟨h0, rfl⟩ := bowl_eq h
    exact .inr (.inl ⟨h0, rfl⟩)

/-- The surface with both sheets passes through the disc in the two arcs. -/
theorem oneSurface_eq {a : ℝ × ℝ} (h : withSheet bentSheet a = ((z.1, 0, 0), z.2)) :
    (z.2 = 0 ∧ a = (z.1, 0)) ∨ (z.2 = z.1 ^ 2 - 1 ∧ a = (z.1 + 5, 0)) := by
  rcases withSheet_eq h with h | ⟨-, h⟩
  · exact .inl h
  · obtain ⟨h0, h1⟩ := bowl_eq h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h1
    exact .inr ⟨h0, Prod.ext (by linarith) h2⟩

/-- A second sheet that crosses the disc in an interior point. -/
def crossingSheet (a : ℝ × ℝ) : Space := ((0, a.1 - 3, a.2), -1 / 2)

/-- A second sheet that touches the disc in an interior point. -/
def tangentSheet (a : ℝ × ℝ) : Space :=
  ((a.1 - 3, (a.1 - 3) ^ 2 + a.2 ^ 2, 0), a.2 - 1 / 2)

/-- A second sheet that passes through the first arc of the disc. -/
def arcSheet (a : ℝ × ℝ) : Space := ((0, a.1 - 3, a.2), 0)

/-- Infinitely many sheets that cross the disc in interior points. -/
def manySheets (a : ℝ × ℝ) : Space := ((0, Int.fract a.1 - 1 / 2, a.2), -1 / (⌊a.1⌋ : ℝ))

/-- Where the crossing sheet meets the disc. -/
theorem crossingSheet_eq_iff {a : ℝ × ℝ} :
    crossingSheet a = ((z.1, 0, 0), z.2) ↔ a = (3, 0) ∧ z = (0, -1 / 2) := by
  obtain ⟨s, w⟩ := a
  obtain ⟨t, r⟩ := z
  simp only [crossingSheet, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨by linarith, h3⟩, h1.symm, h4.symm⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h3.symm, by linarith, h2⟩, h4.symm⟩

/-- Where the infinitely many sheets meet the disc. -/
theorem manySheets_eq_iff {a : ℝ × ℝ} : manySheets a = ((z.1, 0, 0), z.2) ↔
    a = ((⌊a.1⌋ : ℝ) + 1 / 2, 0) ∧ z = (0, -1 / (⌊a.1⌋ : ℝ)) := by
  obtain ⟨s, w⟩ := a
  obtain ⟨t, r⟩ := z
  have h := Int.self_sub_floor s
  simp only [manySheets, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨by linarith, h3⟩, h1.symm, h4.symm⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h3.symm, by linarith, h2⟩, h4.symm⟩

/-- Where the tangent sheet meets the disc. -/
theorem tangentSheet_eq_iff {a : ℝ × ℝ} :
    tangentSheet a = ((z.1, 0, 0), z.2) ↔ a = (3, 0) ∧ z = (0, -1 / 2) := by
  obtain ⟨s, w⟩ := a
  obtain ⟨t, r⟩ := z
  simp only [tangentSheet, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩
    have h5 : s - 3 = 0 := by nlinarith [sq_nonneg (s - 3), sq_nonneg w]
    have h6 : w = 0 := by nlinarith [sq_nonneg (s - 3), sq_nonneg w]
    exact ⟨⟨by linarith, h6⟩, by linarith, by linarith⟩
  · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    norm_num

/-- With a second sheet that meets the disc in one interior point, no more sheets meet than there
have to. -/
theorem encard_sheetsAt_twoSurfaces_le
    (hg : ∀ a z, g a = ((z.1, 0, 0), z.2) → a = (3, 0) ∧ z = (0, -1 / 2)) (hz : z ∈ S) :
    (sheetsAt (fun s : Σ _ : Bool, ℝ × ℝ => twoSurfaces g s.1 s.2) S z).encard ≤
      if z.1 ^ 2 = 1 then 3 else 2 := by
  refine encard_sheetsAt_le hz ⟨false, (z.1, 0)⟩ ⟨true, (z.1, 0)⟩ ⟨false, (3, 0)⟩ fun s hs => ?_
  rcases twoSurfaces_eq hs with h | h | ⟨a, -, ha, rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨rfl, rfl⟩ := hg a z ha
    exact .inr (.inr ⟨by norm_num, by norm_num, rfl⟩)

/-- Such a second sheet meets the disc in finitely many points. -/
theorem finite_twoSurfaces
    (hg : ∀ a z, g a = ((z.1, 0, 0), z.2) → a = (3, 0) ∧ z = (0, -1 / 2)) :
    {z : ℝ × ℝ | z ∈ interior {z : ℝ × ℝ | z.1 ^ 2 - 1 ≤ z.2 ∧ z.2 ≤ 0} ∧
      (sheetsAt (fun s : Σ _ : Bool, ℝ × ℝ => twoSurfaces g s.1 s.2)
        {z : ℝ × ℝ | z.1 ^ 2 - 1 ≤ z.2 ∧ z.2 ≤ 0} z).encard ≠ 1}.Finite := by
  refine (finite_singleton ((0, -1 / 2) : ℝ × ℝ)).subset fun z ⟨hz, hne⟩ =>
    by_contra fun h0 => hne (encard_sheetsAt_eq_one (interior_subset hz) fun s hs => ?_)
  have h1 : z ∈ {z : ℝ × ℝ | z.1 ^ 2 - 1 < z.2 ∧ z.2 < 0} := interior_bigon ▸ hz
  rcases twoSurfaces_eq hs with h | h | ⟨a, -, ha, -⟩
  exacts [h1.2.ne h.1, h1.1.ne' h.1, h0 (hg a z ha).2]

/-- The sheet through the arc misses the open disc. -/
theorem arcSheet_ne {a : ℝ × ℝ} (hz : z.2 < 0) : arcSheet a ≠ ((z.1, 0, 0), z.2) :=
  fun h => hz.ne (congrArg Prod.snd h).symm

/-- The plane normal to the disc. -/
def normalInclusion : ℝ × ℝ →L[ℝ] Space :=
  ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))).prod 0

/-- The disc and its normal plane are transverse. -/
theorem range_normalInclusion_sup : normalInclusion.range ⊔ discInclusion.range = ⊤ :=
  Submodule.eq_top_iff'.2 fun x => Submodule.mem_sup.2
    ⟨((0, x.1.2.1, x.1.2.2), 0), ⟨x.1.2, rfl⟩, ((x.1.1, 0, 0), x.2), ⟨(x.1.1, x.2), rfl⟩,
      Prod.ext (Prod.ext (zero_add _) (Prod.ext (add_zero _) (add_zero _))) (zero_add _)⟩

/-- The differential of the crossing sheet. -/
theorem hasFDerivAt_crossingSheet (a : ℝ × ℝ) :
    HasFDerivAt crossingSheet normalInclusion a := by
  have h := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) a).prodMk
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := a)).sub_const 3).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := a)))).prodMk (hasFDerivAt_const (𝕜 := ℝ) (-1 / 2 : ℝ) a)
  exact h

/-- The differential of the infinitely many sheets at a point of the disc. -/
theorem hasFDerivAt_manySheets {a : ℝ × ℝ} (ha : a.1 = ⌊a.1⌋ + 1 / 2) :
    HasFDerivAt manySheets normalInclusion a := by
  have h := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) a).prodMk
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := a)).sub_const ((⌊a.1⌋ : ℝ) + 1 / 2)).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := a)))).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (-1 / (⌊a.1⌋ : ℝ)) a)
  refine HasFDerivAt.congr_of_eventuallyEq h ?_
  have h1 : Prod.fst ⁻¹' Ioo (⌊a.1⌋ : ℝ) (⌊a.1⌋ + 1) ∈ nhds a :=
    continuous_fst.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [h1] with b hb
  have h2 : ⌊b.1⌋ = ⌊a.1⌋ := Int.floor_eq_iff.2 ⟨hb.1.le, hb.2⟩
  rw [manySheets, Int.fract, h2]
  exact Prod.ext (Prod.ext rfl (Prod.ext (by simp only; ring) rfl)) rfl

/-- The differential of the tangent sheet at the point where it touches the disc. -/
theorem hasFDerivAt_tangentSheet : HasFDerivAt tangentSheet discInclusion (3, 0) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := ((3 : ℝ), (0 : ℝ)))
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := ((3 : ℝ), (0 : ℝ)))
  have h := ((hx.sub_const 3).prodMk ((((hx.sub_const 3).pow 2).add (hy.pow 2)).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) ((3 : ℝ), (0 : ℝ))))).prodMk (hy.sub_const (1 / 2))
  exact h.congr_fderiv (by ext <;> simp [discInclusion])

end Published3.FourManifold
