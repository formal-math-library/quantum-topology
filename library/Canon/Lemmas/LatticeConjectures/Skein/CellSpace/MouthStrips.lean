import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.FlagCircle
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.GluedClasses
import Canon.Lemmas.Surface.Curve
import Canon.Surface.Curve

/-!
# Mouths and strips in a surface glued from triangles

In triangles glued by three changes the points with first coordinate at least one half are the
mouths, discs round the first corners, and those with last coordinate at most the middle one are
the strips along the sides without third corner. Together they are a connected region with one
circle of its rim for each class of flags under the first two changes.

## Main definitions

* `LatticeConjectures.SimplexGluing.mouthStrips`: the mouths and the strips.
* `LatticeConjectures.SimplexGluing.rimCurve`: the circle of the rim round a third corner.

## Main results

* `LatticeConjectures.SimplexGluing.isSimpleClosedCurve_rimCurve`,
  `LatticeConjectures.SimplexGluing.pairwise_disjoint_rimCurve`,
  `LatticeConjectures.SimplexGluing.frontier_mouthStrips`: the rim consists of the circles.
* `LatticeConjectures.SimplexGluing.isConnected_interior_mouthStrips`,
  `LatticeConjectures.SimplexGluing.mouthStrips_subset_closure`: the inside is connected and
  dense.
-/

noncomputable section

namespace LatticeConjectures.SimplexGluing

open Function Set

variable {Φ : Type*} (c : Fin 3 → Φ → Φ)

/-- The mouths and the strips. -/
def mouthStrips : Set (Space c) :=
  {y | 1 / 2 ≤ coordinate 0 y ∨ coordinate 2 y ≤ coordinate 1 y}

/-- The mouths and the strips without their rim. -/
def openMouthStrips : Set (Space c) :=
  {y | 1 / 2 < coordinate 0 y ∨ coordinate 2 y < coordinate 1 y}

/-- The rim of the mouths and strips in one triangle, on a segment: from the middle of a strip to
the corner at the mouth, then along the mouth to its gap. -/
def rimSimplex (w : stdSimplex ℝ (Fin 2)) : stdSimplex ℝ (Fin 3) :=
  ⟨![min (w.1 0) (1 / 2), (1 - w.1 0) / 2, max ((1 - w.1 0) / 2) (w.1 0 / 2)], by
    have h₀ := w.2.1 0
    have h₁ := w.2.1 1
    have hs : w.1 0 + w.1 1 = 1 := by
      have := w.2.2
      rwa [Fin.sum_univ_two] at this
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact le_min h₀ (by norm_num)
      · change (0 : ℝ) ≤ (1 - w.1 0) / 2
        linarith
      · exact le_max_of_le_right (by linarith)
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rcases le_total (w.1 0) (1 / 2) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring⟩

/-- The first two changes, as changes of the rim. -/
def rimEntry : Fin 2 → Fin 3 :=
  ![0, 1]

/-- The first two entries are rim entries. -/
theorem rimEntry_mem (i : Fin 2) : rimEntry i ∈ ({0, 1} : Set (Fin 3)) := by
  fin_cases i <;> simp [rimEntry]

/-- The segments of a class of flags laid onto the rim. -/
def rimMap (K : Quotient (changeSetoid c {0, 1})) :
    Space (classChange c {0, 1} K rimEntry rimEntry_mem) → Space c :=
  Quot.lift (fun a => mk c a.1.1 (rimSimplex a.2)) <| by
    rintro ⟨f, w⟩ ⟨g, w'⟩ ⟨i, rfl, rfl, hi⟩
    refine Quot.sound ⟨rimEntry i, rfl, rfl, ?_⟩
    have hs : w.1 0 + w.1 1 = 1 := by
      have := w.2.2
      rwa [Fin.sum_univ_two] at this
    fin_cases i
    · change min (w.1 0) (1 / 2) = 0
      rw [show w.1 0 = 0 from hi]; norm_num
    · change (1 - w.1 0) / 2 = 0
      rw [show w.1 0 = 1 by linarith [show w.1 1 = 0 from hi]]; norm_num

/-- The circle of the rim round the third corner of a class of flags. -/
def rimCurve (K : Quotient (changeSetoid c {0, 1})) : Set (Space c) :=
  range (rimMap c K)

variable {c}

/-- The value of the rim map. -/
theorem rimMap_mk (K : Quotient (changeSetoid c {0, 1})) (f : ClassFlag c {0, 1} K)
    (w : stdSimplex ℝ (Fin 2)) : rimMap c K (mk _ f w) = mk c f.1 (rimSimplex w) :=
  rfl

/-- The rim map is continuous. -/
theorem continuous_rimMap (K : Quotient (changeSetoid c {0, 1})) : Continuous (rimMap c K) := by
  refine continuous_quot_lift _ (continuous_sigma fun f => (continuous_mk c f.1).comp ?_)
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h : Continuous fun w : stdSimplex ℝ (Fin 2) => w.1 0 := continuous_simplexCoord 0
  fin_cases i
  · exact h.min continuous_const
  · exact (continuous_const.sub h).div_const 2
  · exact ((continuous_const.sub h).div_const 2).max (h.div_const 2)

/-- A rim point has positive last coordinate. -/
theorem rimSimplex_two_pos (w : stdSimplex ℝ (Fin 2)) : 0 < (rimSimplex w).1 2 := by
  change 0 < max ((1 - w.1 0) / 2) (w.1 0 / 2)
  rcases le_total (w.1 0) (1 / 2) with h | h
  · exact lt_max_of_lt_left (by linarith)
  · exact lt_max_of_lt_right (by linarith)

/-- The rim map is injective. -/
theorem injective_rimMap (K : Quotient (changeSetoid c {0, 1})) : Injective (rimMap c K) := by
  intro y y' h
  obtain ⟨f, w, rfl⟩ := exists_mk_eq _ y
  obtain ⟨g, w', rfl⟩ := exists_mk_eq _ y'
  rw [rimMap_mk, rimMap_mk, mk_eq_iff] at h
  obtain ⟨hw, hfg⟩ := h
  have hs : w.1 0 + w.1 1 = 1 := by
    have := w.2.2
    rwa [Fin.sum_univ_two] at this
  have hs' : w'.1 0 + w'.1 1 = 1 := by
    have := w'.2.2
    rwa [Fin.sum_univ_two] at this
  have h1 : (1 - w.1 0) / 2 = (1 - w'.1 0) / 2 :=
    congrArg (fun t : stdSimplex ℝ (Fin 3) => t.1 1) hw
  have hww : w = w' := Subtype.ext <| funext fun i => by
    fin_cases i
    · change w.1 0 = w'.1 0; linarith
    · change w.1 1 = w'.1 1; linarith
  subst hww
  refine (mk_eq_iff _ _ _ _ _).2 ⟨rfl, (changeSetoid_classChange_iff _ f g).2 ?_⟩
  refine changeSetoid_mono c ?_ hfg
  intro i hi
  fin_cases i
  · refine ⟨0, ?_, rfl⟩
    have : min (w.1 0) (1 / 2) = 0 := hi
    change w.1 0 = 0
    rcases min_choice (w.1 0) (1 / 2) with e | e <;> rw [e] at this <;> linarith
  · refine ⟨1, ?_, rfl⟩
    have : (1 - w.1 0) / 2 = 0 := hi
    change w.1 1 = 0
    linarith
  · exact absurd (show (rimSimplex w).1 2 = 0 from hi) (rimSimplex_two_pos w).ne'

/-- Different classes have disjoint circles. -/
theorem pairwise_disjoint_rimCurve :
    Pairwise fun K K' : Quotient (changeSetoid c {0, 1}) =>
      Disjoint (rimCurve c K) (rimCurve c K') := by
  intro K K' hne
  refine disjoint_left.2 ?_
  rintro _ ⟨y, rfl⟩ ⟨y', h⟩
  obtain ⟨f, w, rfl⟩ := exists_mk_eq _ y
  obtain ⟨g, w', rfl⟩ := exists_mk_eq _ y'
  rw [rimMap_mk, rimMap_mk, mk_eq_iff] at h
  obtain ⟨hw, hfg⟩ := h
  refine hne (f.2.symm.trans ((Quotient.sound (changeSetoid_mono c ?_ hfg)).symm.trans g.2))
  intro i hi
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (show (rimSimplex w').1 2 = 0 from hi) (rimSimplex_two_pos w').ne'

/-- The rim consists of the points of the region that are not inside. -/
theorem iUnion_rimCurve : (⋃ K, rimCurve c K) = mouthStrips c \ openMouthStrips c := by
  ext y
  constructor
  · rintro ⟨_, ⟨K, rfl⟩, y, rfl⟩
    obtain ⟨f, w, rfl⟩ := exists_mk_eq _ y
    simp only [rimMap_mk, mouthStrips, openMouthStrips, mem_sdiff, mem_ofPred_eq, coordinate_mk]
    change (1 / 2 ≤ min (w.1 0) (1 / 2) ∨ max ((1 - w.1 0) / 2) (w.1 0 / 2) ≤ (1 - w.1 0) / 2) ∧
      ¬(1 / 2 < min (w.1 0) (1 / 2) ∨ max ((1 - w.1 0) / 2) (w.1 0 / 2) < (1 - w.1 0) / 2)
    refine ⟨?_, not_or.2 ⟨not_lt.2 (min_le_right _ _), not_lt.2 (le_max_left _ _)⟩⟩
    rcases le_total (w.1 0) (1 / 2) with h | h
    · exact Or.inr (max_le le_rfl (by linarith))
    · exact Or.inl (le_min h le_rfl)
  · obtain ⟨f, u, rfl⟩ := exists_mk_eq c y
    rintro ⟨hM, hn⟩
    simp only [mouthStrips, openMouthStrips, mem_ofPred_eq, coordinate_mk] at hM hn
    obtain ⟨hn₁, hn₂⟩ := not_or.1 hn
    have h₀ := u.2.1 0
    have h₁ := u.2.1 1
    have hs : u.1 0 + u.1 1 + u.1 2 = 1 := by
      have := u.2.2
      rwa [Fin.sum_univ_three] at this
    refine mem_iUnion.2 ⟨Quotient.mk _ f, mk _ ⟨f, rfl⟩ ⟨![1 - 2 * u.1 1, 2 * u.1 1], ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · change (0 : ℝ) ≤ 1 - 2 * u.1 1; linarith
      · change (0 : ℝ) ≤ 2 * u.1 1; linarith
    · simp [Fin.sum_univ_two]
    · rw [rimMap_mk]
      refine congrArg (mk c f) (Subtype.ext (funext fun i => ?_))
      fin_cases i
      · change min (1 - 2 * u.1 1) (1 / 2) = u.1 0
        rcases hM with h | h
        · rw [min_eq_right (by linarith)]; linarith
        · rw [min_eq_left (by linarith)]; linarith
      · change (1 - (1 - 2 * u.1 1)) / 2 = u.1 1
        ring
      · change max ((1 - (1 - 2 * u.1 1)) / 2) ((1 - 2 * u.1 1) / 2) = u.1 2
        rcases hM with h | h
        · rw [max_eq_right (by linarith)]; linarith
        · rw [max_eq_left (by linarith)]; linarith

/-- The inside is open. -/
theorem isOpen_openMouthStrips : IsOpen (openMouthStrips c) :=
  (isOpen_lt continuous_const (continuous_coordinate 0)).union
    (isOpen_lt (continuous_coordinate 2) (continuous_coordinate 1))

/-- The region is closed. -/
theorem isClosed_mouthStrips : IsClosed (mouthStrips c) :=
  (isClosed_le continuous_const (continuous_coordinate 0)).union
    (isClosed_le (continuous_coordinate 2) (continuous_coordinate 1))

/-- The point of a segment in a triangle towards one of its corners. -/
def towards (i : Fin 3) (u : stdSimplex ℝ (Fin 3)) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    stdSimplex ℝ (Fin 3) :=
  ⟨(1 - r) • u.1 + r • Pi.single i 1, convex_stdSimplex ℝ (Fin 3) u.2 (single_mem_stdSimplex ℝ i)
    (sub_nonneg.2 hr.2) hr.1 (by ring)⟩

/-- A coordinate on such a segment. -/
theorem towards_apply (i j : Fin 3) (u : stdSimplex ℝ (Fin 3)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (towards i u r hr).1 j = (1 - r) * u.1 j + if j = i then r else 0 := by
  simp only [towards, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero]

/-- A point is in the closure of a set that holds the segment behind it towards a corner. -/
theorem mem_closure_of_towards {A : Set (Space c)} (f : Φ) (u : stdSimplex ℝ (Fin 3)) (i : Fin 3)
    (h : ∀ r (hr : r ∈ Icc (0 : ℝ) 1), 0 < r → mk c f (towards i u r hr) ∈ A) :
    mk c f u ∈ closure A := by
  let γ : Icc (0 : ℝ) 1 → Space c := fun r => mk c f (towards i u r r.2)
  have hγ : Continuous γ := by
    refine (continuous_mk c f).comp (Continuous.subtype_mk ?_ _)
    exact (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const))
  have h0 : γ ⟨0, left_mem_Icc.2 zero_le_one⟩ = mk c f u := by
    refine congrArg (mk c f) (Subtype.ext (funext fun j => ?_))
    rw [towards_apply]
    simp
  rw [← h0]
  refine map_mem_closure hγ (show (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ∈
    closure (Subtype.val ⁻¹' Ioi 0) from ?_) fun r hr => h r r.2 hr
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  simp only [mem_preimage, Subtype.image_preimage_coe]
  rw [show Icc (0 : ℝ) 1 ∩ Ioi 0 = Ioc 0 1 from
    ext fun x => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩, closure_Ioc (by norm_num)]
  exact left_mem_Icc.2 zero_le_one

/-- The inside of the region is the open part. -/
theorem interior_mouthStrips : interior (mouthStrips c) = openMouthStrips c := by
  refine subset_antisymm (fun y hy => ?_)
    (interior_maximal (fun y hy => hy.imp le_of_lt le_of_lt) isOpen_openMouthStrips)
  by_contra hn
  obtain ⟨f, u, rfl⟩ := exists_mk_eq c y
  simp only [openMouthStrips, mem_ofPred_eq, coordinate_mk] at hn
  obtain ⟨hn₁, hn₂⟩ := not_or.1 hn
  have hcl : mk c f u ∈ closure (mouthStrips c)ᶜ := by
    refine mem_closure_of_towards f u 2 fun r hr hr0 hM => ?_
    simp only [mouthStrips, mem_ofPred_eq, coordinate_mk, towards_apply, Fin.reduceEq, if_false,
      if_true, add_zero] at hM
    rcases hM with h | h
    · nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hn₁) (sub_nonneg.2 hr.2)]
    · nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hn₂) (sub_nonneg.2 hr.2)]
  rw [closure_compl] at hcl
  exact hcl hy

/-- The rim is the frontier. -/
theorem frontier_mouthStrips : frontier (mouthStrips c) = ⋃ K, rimCurve c K := by
  rw [frontier, isClosed_mouthStrips.closure_eq, interior_mouthStrips, iUnion_rimCurve]

/-- The inside is dense in the region. -/
theorem mouthStrips_subset_closure : mouthStrips c ⊆ closure (interior (mouthStrips c)) := by
  rw [interior_mouthStrips]
  intro y hy
  obtain ⟨f, u, rfl⟩ := exists_mk_eq c y
  simp only [mouthStrips, mem_ofPred_eq, coordinate_mk] at hy
  rcases hy with h | h
  · refine mem_closure_of_towards f u 0 fun r hr hr0 => Or.inl ?_
    simp only [coordinate_mk, towards_apply, if_true]
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hr.2)]
  · refine mem_closure_of_towards f u 1 fun r hr hr0 => Or.inr ?_
    simp only [coordinate_mk, towards_apply, Fin.reduceEq, if_false, if_true, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hr.2)]

section Connected

variable [Nonempty Φ] (hconn : ∀ f g, changeSetoid c univ f g)

include hconn in
/-- The inside is connected when the flags are. -/
theorem isConnected_openMouthStrips : IsConnected (openMouthStrips c) := by
  let corner : Φ → Space c := fun f => mk c f ⟨_, single_mem_stdSimplex ℝ 0⟩
  have hcorner : ∀ f, corner f ∈ openMouthStrips c := fun f => Or.inl (by
    simp only [corner, coordinate_mk, Pi.single_eq_same]; norm_num)
  let A : Set (stdSimplex ℝ (Fin 3)) := {u | 1 / 2 < u.1 0}
  let B : Set (stdSimplex ℝ (Fin 3)) := {u | u.1 2 < u.1 1}
  have hpre : ∀ U : Set (Fin 3 → ℝ), Convex ℝ U →
      IsPreconnected {u : stdSimplex ℝ (Fin 3) | u.1 ∈ U} := by
    intro U hU
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have e : Subtype.val '' {u : stdSimplex ℝ (Fin 3) | u.1 ∈ U} = stdSimplex ℝ (Fin 3) ∩ U := by
      ext v
      exact ⟨fun ⟨u, hu, e⟩ => e ▸ ⟨u.2, hu⟩, fun h => ⟨⟨v, h.1⟩, h.2, rfl⟩⟩
    rw [e]
    exact ((convex_stdSimplex ℝ (Fin 3)).inter hU).isPreconnected
  have hA : IsPreconnected A := hpre {v | 1 / 2 < v 0}
    (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
  have hB : IsPreconnected B := by
    have := hpre {v | v 2 - v 1 < 0} (convex_halfSpace_lt
      ⟨fun a b => by simp only [Pi.add_apply]; ring, fun r a => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring⟩ _)
    simpa [B, sub_neg] using this
  have hAB : (A ∩ B).Nonempty := ⟨⟨![3 / 4, 1 / 4, 0],
    ⟨fun i => by fin_cases i <;> norm_num, by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num⟩⟩,
      by change (1 : ℝ) / 2 < 3 / 4; norm_num, by change (0 : ℝ) < 1 / 4; norm_num⟩
  obtain ⟨u₀, hu₀A, hu₀B⟩ := hAB
  have hfun : ∀ f, IsPreconnected (mk c f '' (A ∪ B)) := fun f =>
    (hA.union u₀ hu₀A hu₀B hB).image _ (continuous_mk c f).continuousOn
  have hsub : ∀ f, mk c f '' (A ∪ B) ⊆ openMouthStrips c := by
    rintro f _ ⟨u, hu, rfl⟩
    exact hu
  have hstep : ∀ i f, connectedComponentIn (openMouthStrips c) (corner (c i f)) =
      connectedComponentIn (openMouthStrips c) (corner f) := by
    intro i f
    by_cases hi : i = 0
    · subst hi
      let e₁ : stdSimplex ℝ (Fin 3) := ⟨_, single_mem_stdSimplex ℝ 1⟩
      have hsame : mk c (c 0 f) e₁ = mk c f e₁ :=
        (Quot.sound ⟨0, rfl, rfl, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide) (1 : ℝ)⟩).symm
      have he : e₁ ∈ A ∪ B :=
        Or.inr (show (Pi.single 1 1 : Fin 3 → ℝ) 2 < (Pi.single 1 1 : Fin 3 → ℝ) 1 by simp)
      have key : ∀ g, connectedComponentIn (openMouthStrips c) (corner g) =
          connectedComponentIn (openMouthStrips c) (mk c g e₁) := fun g =>
        connectedComponentIn_eq ((hfun g).subset_connectedComponentIn
          ⟨⟨_, single_mem_stdSimplex ℝ 0⟩,
            Or.inl (show 1 / 2 < (Pi.single 0 1 : Fin 3 → ℝ) 0 by norm_num), rfl⟩ (hsub g)
          ⟨e₁, he, rfl⟩)
      rw [key, key, hsame]
    · have : corner (c i f) = corner f :=
        (Quot.sound ⟨i, rfl, rfl, Pi.single_eq_of_ne hi _⟩).symm
      rw [this]
  obtain ⟨f₀⟩ : Nonempty Φ := inferInstance
  refine ⟨⟨_, hcorner f₀⟩, ?_⟩
  have hall : connectedComponentIn (openMouthStrips c) (corner f₀) = openMouthStrips c := by
    refine subset_antisymm (connectedComponentIn_subset _ _) fun y hy => ?_
    obtain ⟨f, u, rfl⟩ := exists_mk_eq c y
    rw [← changeSetoid_induction c (fun f => connectedComponentIn (openMouthStrips c) (corner f))
      (fun i _ f => hstep i f) (hconn f f₀)]
    exact (hfun f).subset_connectedComponentIn
      ⟨_, Or.inl (show 1 / 2 < (Pi.single 0 1 : Fin 3 → ℝ) 0 by norm_num), rfl⟩ (hsub f)
      ⟨u, hy, rfl⟩
  rw [← hall]
  exact isPreconnected_connectedComponentIn

include hconn in
/-- The interior of the region is connected when the flags are. -/
theorem isConnected_interior_mouthStrips : IsConnected (interior (mouthStrips c)) := by
  rw [interior_mouthStrips]
  exact isConnected_openMouthStrips hconn

end Connected

section Curve

variable [Finite Φ] (hinv : ∀ i, Involutive (c i)) (hne : ∀ i f, c i f ≠ f)

include hinv hne in
/-- Each part of the rim is a simple closed curve. -/
theorem isSimpleClosedCurve_rimCurve (K : Quotient (changeSetoid c {0, 1})) :
    Surface.IsSimpleClosedCurve (rimCurve c K) := by
  obtain ⟨f₀, hf₀⟩ := Quotient.exists_rep K
  have : Nonempty (ClassFlag c {0, 1} K) := ⟨⟨f₀, hf₀⟩⟩
  have himage : rimEntry '' (univ : Set (Fin 2)) = {0, 1} := by
    ext i; fin_cases i <;> simp [rimEntry]
  obtain ⟨e⟩ := nonempty_homeomorph_circle (c := classChange c {0, 1} K rimEntry rimEntry_mem)
    (fun i f => Subtype.ext (hinv (rimEntry i) f.1))
    (fun i f h => hne (rimEntry i) f.1 (congrArg Subtype.val h))
    (fun f g => by
      rw [changeSetoid_classChange_iff, himage]
      exact Quotient.exact (f.2.trans g.2.symm))
  have h := Surface.isSimpleClosedCurve_range_of_injective
    (⟨rimMap c K ∘ e.symm, (continuous_rimMap K).comp e.symm.continuous⟩ : C(Circle, Space c))
    ((injective_rimMap K).comp e.symm.injective)
  rwa [ContinuousMap.coe_mk, EquivLike.range_comp (rimMap c K) e.symm] at h

end Curve

end LatticeConjectures.SimplexGluing
