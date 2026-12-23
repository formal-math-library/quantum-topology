/-
Lifted tetrahedra completed by their vertices.
-/
import Canon.Lemmas.FurtherTheory.Ptolemy.Sliding
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Value
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Labels

/-!
# Lifted tetrahedra with their vertices

The lifts of the open tetrahedra become singular simplices of hyperbolic space with the parabolic
fixed points added. They are injective when the four points at infinity of each are different, and
the group glues them across the faces.

## Main definitions and results

* `FurtherNotions.UnorderedGluing.toOpen`: the simplex without its vertices as the open truncated
  tetrahedron.
* `FurtherNotions.UnorderedGluing.IsCompleted`: the completed lifts.
* `FurtherNotions.UnorderedGluing.IsLifted.exists_isCompleted`: they exist.
* `FurtherNotions.UnorderedGluing.IsCompleted.exists_smul_eq`: they are glued by the group.
-/

noncomputable section

open Set Topology TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping Hyperbolic
open Hyperbolic.UpperHalfSpace Hyperbolic.CompleteStructure SingularSubdivision CuspChains
open FurtherTheory (slide slide_of_le slide_corner slide_mem slide_slide slide_comp slide_eq_zero
  continuous_slide)
open scoped MatrixGroups unitInterval OnePoint

namespace FurtherNotions.UnorderedGluing

/-- A point that is no vertex, moved away from the corners. -/
theorem slide_mem_openTruncated {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hx1 : ∀ a, x a ≠ 1) : slide (-1 / 3) x ∈ openTruncated := by
  have hlt : ∀ k, x k < 1 := fun k => lt_of_le_of_ne
    (hx.2 ▸ Finset.single_le_sum (fun l _ => hx.1 l) (Finset.mem_univ k)) (hx1 k)
  have hmem := slide_mem hx hx1 (r := -1 / 3) (by norm_num) fun k => by linarith [hlt k]
  refine ⟨hmem, fun a => ?_⟩
  by_cases h : ∀ j, x j ≤ 1 / 2
  · rw [slide_of_le h]
    linarith [h a]
  push Not at h
  obtain ⟨k, hk⟩ := h
  have hval := slide_corner hx hk.le (hx1 k) (-1 / 3)
  rcases eq_or_ne a k with rfl | hak
  · rw [hval]
    linarith [hlt a]
  · have h2 := Finset.add_le_sum (f := slide (-1 / 3) x) (fun l _ => hmem.1 l) (Finset.mem_univ a)
      (Finset.mem_univ k) hak
    rw [hmem.2, hval] at h2
    linarith

/-- A point of the simplex that is no vertex as a point of the open truncated tetrahedron. -/
def toOpen (x : Splx 3) (hx : ∀ a, x a ≠ 1) : OpenTruncated :=
  ⟨slide (-1 / 3) x, slide_mem_openTruncated x.2 hx⟩

/-- The coordinates of a permuted point. -/
theorem map_perm_apply (π : Equiv.Perm (Fin 4)) (x : Splx 3) (b : Fin 4) :
    stdSimplex.map π x b = x (π.symm b) := by
  have h := stdSimplex.map_apply_of_injOn (φ := π) (z := x) (s := univ) π.injective.injOn
    (subset_univ _) (mem_univ (π.symm b))
  rwa [Equiv.apply_symm_apply] at h

/-- A permuted point is no vertex if the point is none. -/
theorem map_perm_ne_one {x : Splx 3} (hx : ∀ a, x a ≠ 1) (π : Equiv.Perm (Fin 4)) (a : Fin 4) :
    stdSimplex.map π x a ≠ 1 := by
  rw [map_perm_apply]
  exact hx _

/-- Permutations commute with the passage to the open tetrahedron. -/
theorem toOpen_map {x : Splx 3} (hx : ∀ a, x a ≠ 1) (π : Equiv.Perm (Fin 4)) :
    toOpen (stdSimplex.map π x) (map_perm_ne_one hx π) = permTruncated π (toOpen x hx) := by
  refine Subtype.ext ((congrArg (slide (-1 / 3)) (funext (map_perm_apply π x))).trans ?_)
  exact funext (slide_comp π.symm (-1 / 3) x)

/-- Zero coordinates stay zero. -/
theorem toOpen_eq_zero {x : Splx 3} (hx : ∀ a, x a ≠ 1) {a : Fin 4} (h : x a = 0) :
    (toOpen x hx).1 a = 0 :=
  slide_eq_zero h _

/-- A coordinate above one half. -/
theorem toOpen_of_half_lt {x : Splx 3} (hx : ∀ a, x a ≠ 1) {a : Fin 4} (h : 1 / 2 < x a) :
    (toOpen x hx).1 a = x a / 3 + 1 / 3 := by
  refine (slide_corner x.2 h.le (hx a) (-1 / 3)).trans ?_
  show x a + -1 / 3 * (2 * x a - 1) = _
  ring

/-- The passage to the open tetrahedron can be undone. -/
theorem slide_toOpen {x : Splx 3} (hx : ∀ a, x a ≠ 1) : slide 1 (toOpen x hx).1 = x :=
  slide_slide x.2 hx (by norm_num) (by norm_num) (toOpen x hx).2.1 fun k h => by
    have := (toOpen x hx).2.2 k
    change (toOpen x hx).1 k = 1 at h
    linarith

/-- Different points stay different. -/
theorem toOpen_injective {x y : Splx 3} (hx : ∀ a, x a ≠ 1) (hy : ∀ a, y a ≠ 1)
    (h : toOpen x hx = toOpen y hy) : x = y :=
  Subtype.ext ((slide_toOpen hx).symm.trans ((congrArg (fun u => slide 1 u.1) h).trans
    (slide_toOpen hy)))

/-- Nonzero coordinates stay nonzero. -/
theorem toOpen_pos {x : Splx 3} (hx : ∀ a, x a ≠ 1) {a : Fin 4} (h : x a ≠ 0) :
    0 < (toOpen x hx).1 a :=
  ((toOpen x hx).2.1.1 a).lt_of_ne' fun h0 => h
    ((congrFun (slide_toOpen hx) a).symm.trans (slide_eq_zero h0 _))

/-- The passage to the open tetrahedron is continuous. -/
theorem continuous_toOpen :
    Continuous fun x : {x : Splx 3 // ∀ a, x a ≠ 1} => toOpen x.1 x.2 :=
  Continuous.subtype_mk (continuous_pi (continuous_slide continuous_const
    (fun k => (continuous_apply k).comp (continuous_subtype_val.comp continuous_subtype_val))
    fun x => x.2)) _

/-- A point with a coordinate one is a vertex. -/
theorem eq_vertex_of_eq_one {x : Splx 3} {a : Fin 4} (h : x a = 1) : x = stdSimplex.vertex a := by
  ext b
  rw [stdSimplex.vertex_coe, Pi.single_apply]
  split_ifs with hb
  · exact hb ▸ h
  · have h2 := Finset.add_le_sum (f := x) (s := Finset.univ) (fun l _ => x.2.1 l)
      (Finset.mem_univ b) (Finset.mem_univ a) hb
    have h3 : ∑ i, x i = 1 := x.2.2
    have h4 : 0 ≤ x b := x.2.1 b
    linarith

/-- There are points of the open tetrahedron near every truncation triangle. -/
theorem exists_openTruncated_gt (a : Fin 4) {c : ℝ} (hc : c < 2 / 3) :
    ∃ x : OpenTruncated, c < x.1 a := by
  set s : ℝ := (max c (1 / 2) + 2 / 3) / 2
  have h1 : max c (1 / 2) < 2 / 3 := max_lt hc (by norm_num)
  have h2 : c ≤ max c (1 / 2) := le_max_left _ _
  have h3 : 1 / 2 ≤ max c (1 / 2) := le_max_right _ _
  have hs : max c (1 / 2) < s ∧ s < 2 / 3 := by constructor <;> simp only [s] <;> linarith
  refine ⟨⟨fun b => if b = a then s else (1 - s) / 3, ⟨fun b => ?_, ?_⟩, fun b => ?_⟩, ?_⟩
  · dsimp only
    split_ifs <;> linarith
  · fin_cases a <;> simp [Fin.sum_univ_four] <;> ring
  · dsimp only
    split_ifs <;> linarith
  · simp only [if_pos]
    linarith

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
  {hI : ∀ t a, T.ideal t a} {S : CompleteStructure (InteriorSpace T)}
  {str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace} {q : T.Tet → Fin 4 → OnePoint ℂ}
  {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- Simplices `L` of the completed space that are the lifts `str` off their vertices and go to the
parabolic fixed points `p` at their vertices. -/
structure IsCompleted (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace) (p : T.Tet → Fin 4 → S.Cusp)
    (L : letI := cuspAction hΓ; T.Tet → C(Splx 3, (h.ballSystem hΓ).Hat)) : Prop where
  /-- The vertices. -/
  vertex : letI := cuspAction hΓ
    ∀ t a, L t (stdSimplex.vertex a) = (h.ballSystem hΓ).ideal (p t a)
  /-- The other points. -/
  of_ne : letI := cuspAction hΓ
    ∀ t x (hx : ∀ a, x a ≠ 1), L t x = (h.ballSystem hΓ).incl (str t (toOpen x hx))

/-- **The lifts can be completed by their vertices.** -/
theorem IsLifted.exists_isCompleted (hL : IsLifted hI S str q) (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    ∃ (p : T.Tet → Fin 4 → S.Cusp) (L : T.Tet → C(Splx 3, (h.ballSystem hΓ).Hat)),
      (∀ t a, (p t a).1 = q t a) ∧ IsCompleted hΓ h str p L := by
  classical
  let _ := cuspAction hΓ
  have hp : ∀ t a, ∃ p : S.Cusp, p.1 = q t a := fun t a => by
    obtain ⟨c, hc, hmem⟩ := hL.exists_forall_mem_above hΓ h 1
    obtain ⟨x, hx⟩ := exists_openTruncated_gt a hc
    exact (hmem t x a hx).imp fun p hp => hp.1
  choose p hp using hp
  let L : T.Tet → Splx 3 → (h.ballSystem hΓ).Hat := fun t x =>
    if hx : ∀ a, x a ≠ 1 then (h.ballSystem hΓ).incl (str t (toOpen x hx))
    else (h.ballSystem hΓ).ideal (p t (not_forall_not.1 hx).choose)
  have hLv : ∀ t a, L t (stdSimplex.vertex a) = (h.ballSystem hΓ).ideal (p t a) := fun t a => by
    have hx : ¬∀ b, (stdSimplex.vertex a : Splx 3) b ≠ 1 := fun hx => hx a (by simp)
    have e : ∀ c, (stdSimplex.vertex a : Splx 3) c = 1 → c = a := fun c hc => by
      by_contra hne
      rw [stdSimplex.vertex_coe, Pi.single_eq_of_ne hne] at hc
      exact zero_ne_one hc
    show dite _ _ _ = _
    rw [dif_neg hx, e _ (not_forall_not.1 hx).choose_spec]
  have hLi : ∀ t x (hx : ∀ a, x a ≠ 1),
      L t x = (h.ballSystem hΓ).incl (str t (toOpen x hx)) := fun t x hx => dif_pos hx
  refine ⟨p, fun t => ⟨L t, continuous_iff_continuousAt.2 fun x => ?_⟩, hp, hLv, hLi⟩
  by_cases hx : ∀ a, x a ≠ 1
  · have hV : IsOpen {x : Splx 3 | ∀ a, x a ≠ 1} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun a =>
        isOpen_ne_fun ((continuous_apply a).comp continuous_subtype_val) continuous_const
    refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
      (hV.mem_nhds hx)
    refine (((h.ballSystem hΓ).isOpenEmbedding_incl.continuous.comp
      ((hL.continuous t).comp continuous_toOpen)).congr fun y => ?_)
    exact (hLi t y.1 y.2).symm
  · obtain ⟨a, ha⟩ := not_forall_not.1 hx
    obtain rfl := eq_vertex_of_eq_one ha
    refine fun U hU => ?_
    rw [hLv] at hU
    obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
    obtain ⟨A, hA, hAV⟩ := hV.2 (p t a) hpV
    obtain ⟨r, -, hr⟩ := exists_horoball_eq_of_infty_eq (hA.trans (h.coord_infty hΓ (p t a)).symm)
    obtain ⟨c, hc, hmem⟩ := hL.exists_forall_mem_above hΓ h r
    have hW : IsOpen {y : Splx 3 | max (3 * c - 1) (1 / 2) < y a} :=
      isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)
    have hWa : stdSimplex.vertex a ∈ {y : Splx 3 | max (3 * c - 1) (1 / 2) < y a} := by
      rw [mem_ofPred_eq, ha]
      exact max_lt (by linarith) (by norm_num)
    rw [Filter.mem_map]
    filter_upwards [hW.mem_nhds hWa] with y hy
    obtain ⟨hy₁, hy₂⟩ := max_lt_iff.1 hy
    by_cases hy1 : ∀ b, y b ≠ 1
    · obtain ⟨p', hp', hyp⟩ := hmem t (toOpen y hy1) a (by
        rw [toOpen_of_half_lt hy1 hy₂]
        linarith)
      obtain rfl : p' = p t a := Subtype.ext (hp'.trans (hp t a).symm)
      rw [mem_preimage, hLi t y hy1]
      exact hVU (hAV (hr ▸ hyp))
    · obtain ⟨b, hb⟩ := not_forall_not.1 hy1
      obtain rfl := eq_vertex_of_eq_one hb
      obtain rfl : a = b := by
        by_contra hne
        rw [stdSimplex.vertex_coe, Pi.single_eq_of_ne hne] at hy₂
        norm_num at hy₂
      rw [mem_preimage, hLv]
      exact mem_of_mem_nhds hU

/-- The elements of the group at the sides. -/
theorem IsLifted.exists_side (hL : IsLifted hI S str q) (t : T.Tet) (i : Fin 4) :
    ∃ A : SL(2, ℂ), moebius A ∈ S.Γ ∧
      (∀ x : OpenTruncated, x.1 i = 0 → A • str t x =
        str (T.neighbourSide t i).1 (permTruncated (T.gluingPerm t i) x)) ∧
      ∀ b ≠ i, moebiusAtInfinity A (q t b) = q (T.neighbourSide t i).1 (T.gluingPerm t i b) := by
  obtain ⟨⟨f, b⟩, hf⟩ := T.side.surjective (t, i)
  obtain rfl : (T.side (f, b)).1 = t := congrArg Prod.fst hf
  obtain rfl : (T.side (f, b)).2 = i := congrArg Prod.snd hf
  obtain ⟨A, hA, hstr, hq⟩ := hL.face f
  cases b with
  | false =>
    rw [gluingPerm_side_false, neighbourSide_side_false]
    exact ⟨A, hA, hstr, hq⟩
  | true =>
    rw [gluingPerm_side_true, neighbourSide_side_true]
    refine ⟨A⁻¹, by rw [map_inv]; exact S.Γ.inv_mem hA, fun x hx => ?_, fun b hb => ?_⟩
    · have h := hstr (permTruncated (T.perm f).symm x) (by
        rw [permTruncated_apply, Equiv.symm_symm, T.perm_apex, hx])
      rw [inv_smul_eq_iff]
      refine Eq.trans ?_ h.symm
      exact congrArg _ (Subtype.ext (funext fun b => by simp))
    · have h := hq ((T.perm f).symm b) (fun e => hb (by rw [← T.perm_apex, ← e]; simp))
      rw [Equiv.apply_symm_apply] at h
      rw [← h, moebiusAtInfinity_inv_apply]

variable {hΓ : S.IsOriented} {h : S.IsCuspCoordinates m l g a b} {p : T.Tet → Fin 4 → S.Cusp}
  {L : letI := cuspAction hΓ; T.Tet → C(Splx 3, (h.ballSystem hΓ).Hat)}

/-- The completed lifts are injective when the points at infinity are different. -/
theorem IsCompleted.injective (hC : IsCompleted hΓ h str p L) (hL : IsLifted hI S str q)
    (hp : ∀ t a, (p t a).1 = q t a) (hq : ∀ t, Function.Injective (q t)) (t : T.Tet) :
    Function.Injective (L t) := by
  intro x y hxy
  by_cases hx : ∀ a, x a ≠ 1 <;> by_cases hy : ∀ a, y a ≠ 1
  · rw [hC.of_ne t x hx, hC.of_ne t y hy] at hxy
    have e : str t (toOpen x hx) = str t (toOpen y hy) := Sum.inl_injective hxy
    obtain ⟨π, hπ, hv⟩ := hL.exists_match (A := 1) (B := 1)
      (by rw [map_one]; exact S.Γ.one_mem) (by rw [map_one]; exact S.Γ.one_mem)
      ((one_smul _ _).trans (e.trans (one_smul _ _).symm))
    refine toOpen_injective hx hy (hπ.symm ▸ Subtype.ext (funext fun b => ?_))
    have hfix : ∀ b, (toOpen x hx).1 b ≠ 0 → π b = b := fun b hb => hq t (by
      simpa [moebiusAtInfinity_one] using hv b hb)
    rw [permTruncated_apply]
    by_cases hb : (toOpen x hx).1 b = 0
    · by_contra hne
      have := hfix (π.symm b) fun e => hne (hb.trans e.symm)
      rw [Equiv.apply_symm_apply] at this
      exact hne (congrArg _ this)
    · exact congrArg _ ((Equiv.symm_apply_eq π).2 (hfix b hb).symm).symm
  · obtain ⟨a, ha⟩ := not_forall_not.1 hy
    obtain rfl := eq_vertex_of_eq_one ha
    rw [hC.of_ne t x hx, hC.vertex] at hxy
    exact (Sum.inl_ne_inr hxy).elim
  · obtain ⟨a, ha⟩ := not_forall_not.1 hx
    obtain rfl := eq_vertex_of_eq_one ha
    rw [hC.of_ne t y hy, hC.vertex] at hxy
    exact (Sum.inl_ne_inr hxy.symm).elim
  · obtain ⟨a, ha⟩ := not_forall_not.1 hx
    obtain rfl := eq_vertex_of_eq_one ha
    obtain ⟨b, hb⟩ := not_forall_not.1 hy
    obtain rfl := eq_vertex_of_eq_one hb
    rw [hC.vertex, hC.vertex] at hxy
    have e : p t a = p t b := Sum.inr_injective hxy
    rw [hq t ((hp t a).symm.trans ((congrArg Subtype.val e).trans (hp t b)))]

/-- **The completed lifts are glued by the group.** -/
theorem IsCompleted.exists_smul_eq (hC : IsCompleted hΓ h str p L) (hL : IsLifted hI S str q)
    (hp : ∀ t a, (p t a).1 = q t a) (t : T.Tet) (i : Fin 4) :
    letI := cuspAction hΓ
    ∃ γ : S.Γ, ∀ x : Splx 3, x i = 0 →
      γ • L t x = L (T.neighbourSide t i).1 (stdSimplex.map (T.gluingPerm t i) x) := by
  let _ := cuspAction hΓ
  obtain ⟨A, hA, hstr, hq⟩ := hL.exists_side t i
  refine ⟨⟨moebius A, hA⟩, fun x hxi => ?_⟩
  by_cases hx : ∀ a, x a ≠ 1
  · rw [hC.of_ne t x hx, hC.of_ne _ _ (map_perm_ne_one hx _), toOpen_map hx,
      ← hstr _ (toOpen_eq_zero hx hxi)]
    rfl
  · obtain ⟨a, ha⟩ := not_forall_not.1 hx
    obtain rfl := eq_vertex_of_eq_one ha
    have hai : a ≠ i := fun e => by
      subst e
      exact zero_ne_one (hxi.symm.trans ha)
    rw [stdSimplex.map_vertex, hC.vertex, hC.vertex]
    refine congrArg Sum.inr (Subtype.ext ?_)
    rw [hp, ← hq a hai, ← hp]
    exact SiteCells.moebiusAtInfinity_eq_of_moebius_eq (moebius_lift hΓ ⟨moebius A, hA⟩) _

end FurtherNotions.UnorderedGluing
