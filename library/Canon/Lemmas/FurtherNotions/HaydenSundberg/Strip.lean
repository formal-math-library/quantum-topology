/-
Surfaces whose levels are a curve over a window and stand still elsewhere.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.FurtherNotions.HaydenSundberg.ReachBottom
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.EulerParts

/-!
# Strips over a window

Outside a window of the plane the levels of a surface stand still, and over the window they are the
curves `p² = g q t` at a fixed height.  Where the profile `g` is positive, the curve has two
branches and the surface two sheets.  So if two profiles are positive near the lower and the upper
side of the window and agree on these sides, then the Euler characteristics of their surfaces differ
by those of the parts over the window.

## Main definitions

* `FurtherNotions.HaydenSundberg.IsStrip`: a surface of this form;
* `FurtherNotions.HaydenSundberg.rim`: its part off the middle of the window.

## Main results

* `FurtherNotions.HaydenSundberg.IsStrip.exists_isHomologyFinite_sheets`;
* `FurtherNotions.HaydenSundberg.IsStrip.rimHomeomorph`;
* `FurtherNotions.HaydenSundberg.IsStrip.eulerCharacteristic_eq`.
-/

open AlgebraicTopology Diagram Knot Set Topology
open Knot.SeifertAlgorithm (lift vertProj_lift lift_apply_two lift_vertProj)

noncomputable section

namespace FurtherNotions.HaydenSundberg

variable {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {h c : ℝ}
  {K : Set (EuclideanSpace ℝ (Fin 3))} {S S' : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {g g' : ℝ → ℝ → ℝ}

/-- The coordinates `(p, q)` of the shadow of a point of space and time. -/
def coord (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  e.symm (vertProj z.1)

/-- The point with given coordinates, height and time. -/
def place (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (p q h t : ℝ) :
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  (lift (e !₂[p, q]) h, t)

/-- The coordinates are continuous. -/
theorem continuous_coord (i : Fin 2) :
    Continuous fun z : EuclideanSpace ℝ (Fin 3) × ℝ => coord e z i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    ((e.symm.toAffineMap.continuous_of_finiteDimensional).comp
      (continuous_vertProj.comp continuous_fst))

/-- The point with the coordinates `(p, q)` has these coordinates. -/
theorem coord_place (p q h t : ℝ) : coord e (place e p q h t) = !₂[p, q] := by
  rw [coord, place, vertProj_lift, e.symm_apply_apply]

/-- A point of space and time is given by its coordinates, its height and its time. -/
theorem place_coord (z : EuclideanSpace ℝ (Fin 3) × ℝ) :
    place e (coord e z 0) (coord e z 1) (z.1 2) z.2 = z := by
  have h1 : (!₂[coord e z 0, coord e z 1] : EuclideanSpace ℝ (Fin 2)) = coord e z := by
    ext i
    fin_cases i <;> rfl
  rw [place, h1, coord, e.apply_symm_apply, lift_vertProj]

/-- The point depends continuously on its coordinates, height and time. -/
theorem continuous_place :
    Continuous fun y : ℝ × ℝ × ℝ × ℝ => place e y.1 y.2.1 y.2.2.1 y.2.2.2 := by
  have he : Continuous e := e.toAffineMap.continuous_of_finiteDimensional
  have h1 : Continuous fun y : ℝ × ℝ × ℝ × ℝ => e !₂[y.1, y.2.1] := he.comp (by fun_prop)
  unfold place lift
  fun_prop

/-- The levels of `S` stand still outside the window, where they are `K`, and over the window they
are the curves `p² = g q t` at the height `h`. -/
structure IsStrip (S : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (h : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (g : ℝ → ℝ → ℝ) : Prop where
  slab : ∀ z ∈ S, z.2 ∈ Icc (0 : ℝ) 1
  outside : ∀ z : EuclideanSpace ℝ (Fin 3) × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → coord e z ∉ unitSquare →
    (z ∈ S ↔ z.1 ∈ K)
  inside : ∀ z : EuclideanSpace ℝ (Fin 3) × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → coord e z ∈ unitSquare →
    (z ∈ S ↔ z.1 2 = h ∧ coord e z 0 ^ 2 = g (coord e z 1) z.2)
  lt_one : ∀ q, |q| ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, g q t < 1

/-- The part of `S` off the middle `|q| ≤ c` of the window. -/
def rim (S : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {z ∈ S | coord e z ∈ unitSquare → c < |coord e z 1|}

/-- The profile `g` is positive and continuous off the middle `|q| ≤ c` of the window. -/
structure IsRimProfile (c : ℝ) (g : ℝ → ℝ → ℝ) : Prop where
  pos : ∀ q, c < |q| → |q| ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, 0 < g q t
  continuousOn : ContinuousOn (fun y : ℝ × ℝ => g y.1 y.2) ({q | c < |q| ∧ |q| ≤ 1} ×ˢ Icc 0 1)

/-- Over the window the points of the surface with profile `g` are moved to that with profile `g'`,
along the first coordinate. -/
def slide (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (g g' : ℝ → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  open Classical in
  if coord e z ∈ unitSquare then
    place e (Real.sqrt (g' (coord e z 1) z.2 / g (coord e z 1) z.2) * coord e z 0) (coord e z 1)
      (z.1 2) z.2
  else z

namespace IsStrip

/-- Where the profile is positive, each of the two sheets is contractible: it is the graph of a
square root. -/
theorem contractibleSpace_sheet (hS : IsStrip S e h K g) {I : Set ℝ} (hI : Convex ℝ I)
    (hne : I.Nonempty) (hI1 : ∀ q ∈ I, |q| ≤ 1) (hpos : ∀ q ∈ I, ∀ t ∈ Icc (0 : ℝ) 1, 0 < g q t)
    (hc : ContinuousOn (fun y : ℝ × ℝ => g y.1 y.2) (I ×ˢ Icc 0 1)) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ContractibleSpace
      ↥{z ∈ S | coord e z ∈ unitSquare ∧ coord e z 1 ∈ I ∧ 0 < ε * coord e z 0} := by
  have hsq : ∀ y ∈ I ×ˢ Icc (0 : ℝ) 1, (ε * Real.sqrt (g y.1 y.2)) ^ 2 = g y.1 y.2 := fun y hy => by
    rw [mul_pow, hε, one_mul, Real.sq_sqrt (hpos _ hy.1 _ hy.2).le]
  let f : ↥{z ∈ S | coord e z ∈ unitSquare ∧ coord e z 1 ∈ I ∧ 0 < ε * coord e z 0} ≃ₜ
      ↥(I ×ˢ Icc (0 : ℝ) 1) :=
    { toFun := fun z => ⟨(coord e z 1, z.1.2), z.2.2.2.1, hS.slab _ z.2.1⟩
      invFun := fun y => ⟨place e (ε * Real.sqrt (g y.1.1 y.1.2)) y.1.1 h y.1.2, by
        have hw : (!₂[ε * Real.sqrt (g y.1.1 y.1.2), y.1.1] : EuclideanSpace ℝ (Fin 2)) ∈
            unitSquare := by
          refine ⟨?_, hI1 _ y.2.1⟩
          show |ε * Real.sqrt (g y.1.1 y.1.2)| ≤ 1
          rw [← sq_le_one_iff_abs_le_one, hsq _ y.2]
          exact (hS.lt_one _ (hI1 _ y.2.1) _ y.2.2).le
        refine ⟨(hS.inside _ y.2.2 (by rwa [coord_place])).2 ⟨lift_apply_two _ _, ?_⟩, ?_⟩ <;>
          rw [coord_place]
        · exact hsq _ y.2
        · refine ⟨hw, y.2.1, ?_⟩
          show 0 < ε * (ε * Real.sqrt (g y.1.1 y.1.2))
          rw [← mul_assoc, ← sq, hε, one_mul]
          exact Real.sqrt_pos.2 (hpos _ y.2.1 _ y.2.2)⟩
      left_inv := fun z => by
        obtain ⟨h1, h2⟩ := (hS.inside _ (hS.slab _ z.2.1) z.2.2.1).1 z.2.1
        have h3 : ε * coord e z 0 = Real.sqrt (g (coord e z 1) z.1.2) := by
          rw [← h2, ← Real.sqrt_sq z.2.2.2.2.le, mul_pow, hε, one_mul]
        refine Subtype.ext ?_
        show place e (ε * Real.sqrt (g (coord e z 1) z.1.2)) (coord e z 1) h z.1.2 = z.1
        rw [← h3, ← mul_assoc, ← sq, hε, one_mul, ← h1, place_coord]
      right_inv := fun y => by
        refine Subtype.ext (Prod.ext ?_ rfl)
        show coord e (place e _ _ _ _) 1 = _
        rw [coord_place]
        rfl
      continuous_toFun := (((continuous_coord 1).comp continuous_subtype_val).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun y : ↥(I ×ˢ Icc (0 : ℝ) 1) => Real.sqrt (g y.1.1 y.1.2) :=
          Real.continuous_sqrt.comp (continuousOn_iff_continuous_domRestrict.1 hc)
        exact continuous_place.comp ((continuous_const.mul h1).prodMk
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)))) }
  have : ContractibleSpace ↥(I ×ˢ Icc (0 : ℝ) 1) :=
    (hI.prod (convex_Icc 0 1)).contractibleSpace (hne.prod ⟨0, by simp⟩)
  exact f.contractibleSpace

/-- Over pieces of the window on which the profile is positive there are two sheets for each. -/
theorem exists_isHomologyFinite_sheets (hS : IsStrip S e h K g) {ι : Type} [Fintype ι]
    {J : ι → Set ℝ} (hJ : ∀ i, IsOpen (J i)) (hJ' : ∀ i, Convex ℝ (J i))
    (hne : ∀ i, (J i ∩ Icc (-1) 1).Nonempty) (hd : Pairwise (Function.onFun Disjoint J))
    (hpos : ∀ i, ∀ q ∈ J i ∩ Icc (-1) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < g q t)
    (hc : ∀ i, ContinuousOn (fun y : ℝ × ℝ => g y.1 y.2) ((J i ∩ Icc (-1) 1) ×ˢ Icc 0 1)) :
    ∃ N, IsHomologyFinite ↥{z ∈ S | coord e z ∈ unitSquare ∧ ∃ i, coord e z 1 ∈ J i} N ∧
      eulerCharacteristic ↥{z ∈ S | coord e z ∈ unitSquare ∧ ∃ i, coord e z 1 ∈ J i} =
        2 * Fintype.card ι := by
  let T : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    {z ∈ S | coord e z ∈ unitSquare ∧ ∃ i, coord e z 1 ∈ J i}
  let σ : Bool → ℝ := fun b => cond b 1 (-1)
  let W : Bool × ι → Set T := fun k => {z | coord e z 1 ∈ J k.2 ∧ 0 < σ k.1 * coord e z 0}
  have hW : ∀ k, IsOpen (W k) := fun k =>
    ((hJ k.2).preimage ((continuous_coord 1).comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const
        (continuous_const.mul ((continuous_coord 0).comp continuous_subtype_val)))
  have hdW : Pairwise (Function.onFun Disjoint W) := fun k k' hk => disjoint_left.2
    fun z hz hz' => hk (Prod.ext (by
      obtain ⟨b, i⟩ := k
      obtain ⟨b', i'⟩ := k'
      have h2 := hz.2
      have h2' := hz'.2
      cases b <;> cases b' <;> first | rfl | simp only [σ, cond] at h2 h2'; linarith)
      (by_contra fun hi => disjoint_left.1 (hd hi) hz.1 hz'.1))
  have hcov : ⋃ k, W k = univ := eq_univ_of_forall fun z => by
    obtain ⟨hz, hw, i, hi⟩ := z.2
    have ht := hS.slab _ hz
    have h2 := ((hS.inside _ ht hw).1 hz).2 ▸ hpos i _ ⟨hi, abs_le.1 hw.2⟩ _ ht
    rcases lt_or_gt_of_ne (sq_pos_iff.1 h2) with h | h
    · exact mem_iUnion.2 ⟨(false, i), hi, by simpa [σ] using h⟩
    · exact mem_iUnion.2 ⟨(true, i), hi, by simpa [σ] using h⟩
  have hcon : ∀ k, ContractibleSpace (W k) := fun k => by
    have := hS.contractibleSpace_sheet ((hJ' k.2).inter (convex_Icc (-1) 1)) (hne k.2)
      (fun q hq => abs_le.2 hq.2) (hpos k.2) (hc k.2) (ε := σ k.1) (by cases k.1 <;> simp [σ])
    exact (SingularHomology.subspaceHomeomorph (W k) (W := {z ∈ S | coord e z ∈ unitSquare ∧
      coord e z 1 ∈ J k.2 ∩ Icc (-1) 1 ∧ 0 < σ k.1 * coord e z 0})
      (fun z hz => ⟨hz.1, hz.2.1, k.2, hz.2.2.1.1⟩) fun z =>
        ⟨fun hz => ⟨z.2.1, z.2.2.1, ⟨hz.1, abs_le.1 z.2.2.1.2⟩, hz.2⟩,
          fun hz => ⟨hz.2.2.1.1, hz.2.2.2⟩⟩).contractibleSpace
  obtain ⟨N, -, hN, hχ⟩ := exists_isHomologyFinite_of_parts W hW hdW Finset.univ
    fun k _ => isHomologyFinite_of_contractibleSpace (X := W k)
  rw [show (⋃ k ∈ (Finset.univ : Finset (Bool × ι)), W k) = univ by simpa using hcov] at hN hχ
  refine ⟨N, hN.of_homeomorph (Homeomorph.Set.univ T), ?_⟩
  rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ T), hχ,
    Finset.sum_congr rfl fun k _ => BordismB.eulerCharacteristic_eq_one_of_contractibleSpace (W k)]
  simp

/-- The slide maps the one surface to the other off the middle of the window, and back. -/
theorem slide_mem (hS : IsStrip S e h K g) (hS' : IsStrip S' e h K g') (hg : IsRimProfile c g)
    (hg' : IsRimProfile c g') {z : EuclideanSpace ℝ (Fin 3) × ℝ} (hz : z ∈ rim S e c) :
    slide e g g' z ∈ rim S' e c ∧ slide e g' g (slide e g g' z) = z := by
  have ht := hS.slab _ hz.1
  by_cases hw : coord e z ∈ unitSquare
  swap
  · rw [slide, slide, if_neg hw, if_neg hw]
    exact ⟨⟨(hS'.outside _ ht hw).2 ((hS.outside _ ht hw).1 hz.1), fun h => absurd h hw⟩, rfl⟩
  obtain ⟨h1, h2⟩ := (hS.inside _ ht hw).1 hz.1
  have a0 := hg.pos _ (hz.2 hw) hw.2 _ ht
  have b0 := hg'.pos _ (hz.2 hw) hw.2 _ ht
  set w := slide e g g' z with hwz
  rw [slide, if_pos hw] at hwz
  have hc0 : coord e w 0 =
      Real.sqrt (g' (coord e z 1) z.2 / g (coord e z 1) z.2) * coord e z 0 := by
    rw [hwz, coord_place]
    rfl
  have hc1 : coord e w 1 = coord e z 1 := by
    rw [hwz, coord_place]
    rfl
  have hsq : coord e w 0 ^ 2 = g' (coord e z 1) z.2 := by
    rw [hc0, mul_pow, Real.sq_sqrt (div_nonneg b0.le a0.le), h2, div_mul_cancel₀ _ a0.ne']
  have ht' : w.2 = z.2 := by rw [hwz, place]
  have hh' : w.1 2 = z.1 2 := by rw [hwz, place, lift_apply_two]
  have hw' : coord e w ∈ unitSquare := by
    refine ⟨?_, hc1 ▸ hw.2⟩
    rw [← sq_le_one_iff_abs_le_one, hsq]
    exact (hS'.lt_one _ hw.2 _ ht).le
  refine ⟨⟨(hS'.inside _ (ht' ▸ ht) hw').2 ⟨hh'.trans h1, by rw [hsq, hc1, ht']⟩, fun _ => ?_⟩, ?_⟩
  · rw [hc1]
    exact hz.2 hw
  · rw [slide, if_pos hw', hc0, hc1, ht', hh', ← mul_assoc,
      ← Real.sqrt_mul (div_nonneg a0.le b0.le), div_mul_div_cancel₀ b0.ne', div_self a0.ne',
      Real.sqrt_one, one_mul, place_coord]

/-- The slide is continuous if the two profiles agree on the lower and the upper side. -/
theorem continuous_slide (hS : IsStrip S e h K g) (hg : IsRimProfile c g)
    (hg' : IsRimProfile c g') (hside : ∀ q, |q| = 1 → ∀ t ∈ Icc (0 : ℝ) 1, g q t = g' q t) :
    Continuous fun z : rim S e c => slide e g g' z := by
  have h0 : Continuous fun z : rim S e c => coord e z 0 :=
    (continuous_coord 0).comp continuous_subtype_val
  have h1 : Continuous fun z : rim S e c => coord e z 1 :=
    (continuous_coord 1).comp continuous_subtype_val
  let A : Set (rim S e c) := {z | coord e z ∈ unitSquare}
  let B : Set (rim S e c) := {z | 1 ≤ |coord e z 0|} ∪ {z | 1 ≤ |coord e z 1|}
  have hA : IsClosed A :=
    (isClosed_le h0.abs continuous_const).inter (isClosed_le h1.abs continuous_const)
  have hB : IsClosed B :=
    (isClosed_le continuous_const h0.abs).union (isClosed_le continuous_const h1.abs)
  have hAB : A ∪ B = univ := eq_univ_of_forall fun z => by
    by_cases hz : |coord e z 0| ≤ 1 ∧ |coord e z 1| ≤ 1
    · exact .inl hz
    · rw [not_and_or, not_le, not_le] at hz
      exact .inr (hz.imp le_of_lt le_of_lt)
  rw [← continuousOn_univ, ← hAB]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · have hm : MapsTo (fun z : rim S e c => (coord e z 1, z.1.2)) A
        ({q | c < |q| ∧ |q| ≤ 1} ×ˢ Icc (0 : ℝ) 1) := fun z hz =>
      ⟨⟨z.2.2 hz, hz.2⟩, hS.slab _ z.2.1⟩
    have hy : ContinuousOn (fun z : rim S e c => (coord e z 1, z.1.2)) A :=
      (h1.prodMk (continuous_snd.comp continuous_subtype_val)).continuousOn
    have hd : ContinuousOn (fun z : rim S e c =>
        g' (coord e z 1) z.1.2 / g (coord e z 1) z.1.2) A :=
      (hg'.continuousOn.comp hy hm).div (hg.continuousOn.comp hy hm) fun z hz =>
        (hg.pos _ (z.2.2 hz) hz.2 _ (hS.slab _ z.2.1)).ne'
    refine ContinuousOn.congr ?_ fun z hz => if_pos hz
    exact continuous_place.comp_continuousOn
      (((Real.continuous_sqrt.comp_continuousOn hd).mul h0.continuousOn).prodMk
        (h1.continuousOn.prodMk (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_snd.comp continuous_subtype_val)).continuousOn))
  · refine continuous_subtype_val.continuousOn.congr fun z hz => ?_
    by_cases hw : coord e z ∈ unitSquare
    swap
    · exact if_neg hw
    have ht := hS.slab _ z.2.1
    have hq : |coord e z 1| = 1 := by
      refine le_antisymm hw.2 (hz.resolve_left fun h => ?_)
      have : |coord e z 0| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one, ((hS.inside _ ht hw).1 z.2.1).2]
        exact hS.lt_one _ hw.2 _ ht
      exact this.not_ge h
    show slide e g g' z = z
    rw [slide, if_pos hw, ← hside _ hq _ ht, div_self (hg.pos _ (z.2.2 hw) hw.2 _ ht).ne',
      Real.sqrt_one, one_mul, place_coord]

/-- Off the middle of the window two surfaces are alike if their profiles are positive there and
agree on the lower and the upper side. -/
def rimHomeomorph (hS : IsStrip S e h K g) (hS' : IsStrip S' e h K g') (hg : IsRimProfile c g)
    (hg' : IsRimProfile c g') (hside : ∀ q, |q| = 1 → ∀ t ∈ Icc (0 : ℝ) 1, g q t = g' q t) :
    rim S e c ≃ₜ rim S' e c where
  toFun z := ⟨slide e g g' z, (hS.slide_mem hS' hg hg' z.2).1⟩
  invFun z := ⟨slide e g' g z, (hS'.slide_mem hS hg' hg z.2).1⟩
  left_inv z := Subtype.ext (hS.slide_mem hS' hg hg' z.2).2
  right_inv z := Subtype.ext (hS'.slide_mem hS hg' hg z.2).2
  continuous_toFun := (hS.continuous_slide hg hg' hside).subtype_mk _
  continuous_invFun :=
    (hS'.continuous_slide hg' hg fun q hq t ht => (hside q hq t ht).symm).subtype_mk _

/-- **Inclusion and exclusion**: the part over the window and the part off its middle share four
sheets. -/
theorem eulerCharacteristic_eq (hS : IsStrip S e h K g) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hg : IsRimProfile c g) {N : ℕ} (hN : IsHomologyFinite S N)
    (hW : IsHomologyFinite ↥(S ∩ {z | coord e z ∈ unitSquare}) N) :
    eulerCharacteristic S = eulerCharacteristic (rim S e c) +
      eulerCharacteristic ↥(S ∩ {z | coord e z ∈ unitSquare}) - 4 := by
  have h0 : Continuous fun z : S => |coord e z 0| :=
    ((continuous_coord 0).comp continuous_subtype_val).abs
  have h1 : Continuous fun z : S => |coord e z 1| :=
    ((continuous_coord 1).comp continuous_subtype_val).abs
  let J : Bool → Set ℝ := fun b => {q | c < cond b 1 (-1) * q}
  have hJ : ∀ q, (∃ b, q ∈ J b) ↔ c < |q| := fun q => by
    simp only [J, Bool.exists_bool, cond, mem_ofPred_eq, lt_abs, neg_mul, one_mul]
    exact or_comm
  have hJ1 : ∀ b, J b ∩ Icc (-1) 1 ⊆ {q | c < |q| ∧ |q| ≤ 1} := fun b q hq =>
    ⟨(hJ q).1 ⟨b, hq.1⟩, abs_le.2 hq.2⟩
  obtain ⟨N', hI, h4⟩ := hS.exists_isHomologyFinite_sheets (J := J)
    (fun b => isOpen_lt continuous_const (by fun_prop))
    (fun b => convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (cond b (1 : ℝ) (-1))) c)
    (fun b => ⟨cond b 1 (-1), by cases b <;> simpa [J] using hc1, by cases b <;> simp⟩)
    (fun b b' hb => disjoint_left.2 fun q (hq : c < _) (hq' : c < _) => by
      cases b <;> cases b' <;> first | exact hb rfl | simp only [cond] at hq hq'; linarith)
    (fun b q hq => hg.pos q (hJ1 b hq).1 (hJ1 b hq).2)
    (fun b => hg.continuousOn.mono (prod_mono_left (hJ1 b)))
  let U : Set S := {z | coord e z ∈ unitSquare}
  let V : Set S := {z | coord e z ∈ unitSquare → c < |coord e z 1|}
  have hVo : IsOpen V := by
    have : V = ({z : S | coord e z ∈ unitSquare} ∩ {z : S | |coord e z 1| ≤ c})ᶜ := by
      ext z
      simp [V]
    rw [this]
    exact (((isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)).inter
      (isClosed_le h1 continuous_const)).isOpen_compl
  have hcov : interior V ∪ interior U = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ V
    · exact .inl (hVo.interior_eq.symm ▸ hz)
    · obtain ⟨hw, hq⟩ := Classical.not_imp.1 hz
      refine .inr (mem_interior.2 ⟨{z | |coord e z 0| < 1} ∩ {z | |coord e z 1| < 1},
        fun z hz => ⟨hz.1.le, hz.2.le⟩, (isOpen_lt h0 continuous_const).inter
          (isOpen_lt h1 continuous_const), ?_, (not_lt.1 hq).trans_lt hc1⟩)
      have ht := hS.slab _ z.2
      show |coord e z 0| < 1
      rw [← sq_lt_one_iff_abs_lt_one, ((hS.inside _ ht hw).1 z.2).2]
      exact hS.lt_one _ hw.2 _ ht
  let eU : U ≃ₜ ↥(S ∩ {z | coord e z ∈ unitSquare}) :=
    SingularHomology.subspaceHomeomorph U inter_subset_left fun z =>
      ⟨fun hz => ⟨z.2, hz⟩, And.right⟩
  let eV : V ≃ₜ rim S e c :=
    SingularHomology.subspaceHomeomorph V (fun z hz => hz.1) fun z =>
      ⟨fun hz => ⟨z.2, hz⟩, And.right⟩
  let eI : ↥(V ∩ U) ≃ₜ ↥{z ∈ S | coord e z ∈ unitSquare ∧ ∃ b, coord e z 1 ∈ J b} :=
    SingularHomology.subspaceHomeomorph _ (fun z hz => hz.1) fun z =>
      ⟨fun hz => ⟨z.2, hz.2, (hJ _).2 (hz.1 hz.2)⟩, fun hz => ⟨fun _ => (hJ _).1 hz.2.2, hz.2.1⟩⟩
  have hI' := (hI.of_homeomorph eI.symm).mono (le_max_right N N')
  have hV := (hN.mono (le_max_left N N')).left_of_cover hcov hI'
  rw [(IsHomologyFinite.of_cover V U hcov hV ((hW.of_homeomorph eU.symm).mono (le_max_left N N'))
    hI').2, eulerCharacteristic_eq_of_homeomorph eU, eulerCharacteristic_eq_of_homeomorph eV,
    eulerCharacteristic_eq_of_homeomorph eI, h4]
  simp

end IsStrip

end FurtherNotions.HaydenSundberg

end
