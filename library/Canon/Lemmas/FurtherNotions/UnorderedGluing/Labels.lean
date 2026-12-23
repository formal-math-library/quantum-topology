/-
The vertices of lifted tetrahedra are parabolic fixed points.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CuspLabel
import Canon.Lemmas.FurtherNotions.UnorderedGluing.OpenLifts

/-!
# Lifts near the vertices

A point of hyperbolic space near a vertex of a translated lift is labelled by the point at infinity
of this vertex. The label is unique and locally constant. All points of a deep horoball at a
parabolic fixed point have labels, so one label, which a parabolic element fixes. Hence this label
is the parabolic fixed point, and near a vertex the lifts go into the horoballs at its point at
infinity.

## Main definitions and results

* `FurtherNotions.UnorderedGluing.IsLabel`: labels.
* `FurtherNotions.UnorderedGluing.IsLifted.exists_match`: lifts through one point are glued.
* `FurtherNotions.UnorderedGluing.IsLifted.exists_isLabel_cusp`: the labels near the cusps.
* `FurtherNotions.UnorderedGluing.IsLifted.exists_forall_mem_above`: the lifts near a vertex.
-/

noncomputable section

open Set Topology TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping Hyperbolic
open Hyperbolic.UpperHalfSpace Hyperbolic.CompleteStructure
open scoped MatrixGroups unitInterval OnePoint

namespace FurtherNotions.UnorderedGluing

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
  {hI : ∀ t a, T.ideal t a} {S : CompleteStructure (InteriorSpace T)}
  {str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace} {q : T.Tet → Fin 4 → OnePoint ℂ}

namespace IsLifted

/-- The lifts at glued points are carried to each other by an element of the group, together with
the points at infinity of the support. -/
theorem exists_gluing (hL : IsLifted hI S str q) {t t' : T.Tet} {x y : OpenTruncated}
    (h : interiorPoint hI t x = interiorPoint hI t' y) :
    ∃ C : SL(2, ℂ), moebius C ∈ S.Γ ∧ C • str t x = str t' y ∧
      ∃ π : Equiv.Perm (Fin 4), y = permTruncated π x ∧
        ∀ b, x.1 b ≠ 0 → moebiusAtInfinity C (q t b) = q t' (π b) := by
  suffices H : ∀ p r, Relation.EqvGen (OpenStep T) p r → ∃ C : SL(2, ℂ), moebius C ∈ S.Γ ∧
      C • str p.1 p.2 = str r.1 r.2 ∧ ∃ π : Equiv.Perm (Fin 4), r.2 = permTruncated π p.2 ∧
        ∀ b, p.2.1 b ≠ 0 → moebiusAtInfinity C (q p.1 b) = q r.1 (π b) from
    H (t, x) (t', y) ((interiorPoint_eq_iff hI).1 h)
  intro p r hpr
  induction hpr with
  | rel p r h =>
    obtain ⟨f, h1, h2, h3, h4⟩ := h
    obtain ⟨C, hC, hstr, hq⟩ := hL.face f
    obtain ⟨pt, px⟩ := p
    obtain ⟨rt, rx⟩ := r
    subst h1 h3 h4
    exact ⟨C, hC, hstr px h2, T.perm f, rfl, fun b hb => hq b fun e => hb (e ▸ h2)⟩
  | refl p =>
    exact ⟨1, by rw [map_one]; exact S.Γ.one_mem, one_smul _ _, 1, rfl,
      fun b _ => moebiusAtInfinity_one _⟩
  | symm p r _ ih =>
    obtain ⟨C, hC, hp, π, hx, hq⟩ := ih
    refine ⟨C⁻¹, by rw [map_inv]; exact S.Γ.inv_mem hC, by rw [← hp, inv_smul_smul], π.symm,
      ?_, fun b hb => ?_⟩
    · rw [hx]
      exact Subtype.ext (funext fun b => by simp)
    · have := hq (π.symm b) (by rwa [hx] at hb)
      rw [Equiv.apply_symm_apply] at this
      rw [← this, moebiusAtInfinity_inv_apply]
  | trans p r s _ _ ih ih' =>
    obtain ⟨C, hC, hp, π, hx, hq⟩ := ih
    obtain ⟨C', hC', hr, π', hx', hq'⟩ := ih'
    refine ⟨C' * C, by rw [map_mul]; exact S.Γ.mul_mem hC' hC, by rw [mul_smul, hp, hr],
      π' * π, ?_, fun b hb => ?_⟩
    · rw [hx', hx]
      rfl
    · rw [moebiusAtInfinity_mul, hq b hb, hq' (π b) (by rw [hx]; simpa using hb)]
      rfl

/-- Translates of the lifts that pass through one point differ by a gluing, which carries the
points at infinity of the support of the point. -/
theorem exists_match (hL : IsLifted hI S str q) {A B : SL(2, ℂ)} (hA : moebius A ∈ S.Γ)
    (hB : moebius B ∈ S.Γ) {t t' : T.Tet} {x y : OpenTruncated}
    (h : A • str t x = B • str t' y) :
    ∃ π : Equiv.Perm (Fin 4), y = permTruncated π x ∧ ∀ b, x.1 b ≠ 0 →
      moebiusAtInfinity B (q t' (π b)) = moebiusAtInfinity A (q t b) := by
  have heq : interiorPoint hI t x = interiorPoint hI t' y := by
    rw [← hL.proj, ← hL.proj]
    exact (S.proj_apply_of_mem hA _).symm.trans ((congrArg S.proj h).trans
      (S.proj_apply_of_mem hB _))
  obtain ⟨C, hC, hp, π, hx, hq⟩ := hL.exists_gluing heq
  refine ⟨π, hx, fun b hb => ?_⟩
  rw [← hq b hb, ← moebiusAtInfinity_mul]
  refine SiteCells.moebiusAtInfinity_eq_of_moebius_eq ?_ _
  rw [← hp, ← mul_smul] at h
  refine (inv_mul_eq_one.1 (S.free ((moebius A)⁻¹ * moebius (B * C)) ?_ (str t x) ?_)).symm
  · exact S.Γ.mul_mem (S.Γ.inv_mem hA) (by rw [map_mul]; exact S.Γ.mul_mem hB hC)
  · rw [IsometryEquiv.mul_apply]
    show (moebius A)⁻¹ ((B * C) • str t x) = _
    rw [← h]
    exact IsometryEquiv.inv_apply_self (moebius A) _

end IsLifted

variable (S str q) in
/-- The point `X` lies in a translate of a lift near a vertex, whose point at infinity is `V`. -/
def IsLabel (X : Hyperbolic.UpperHalfSpace) (V : OnePoint ℂ) : Prop :=
  ∃ A : SL(2, ℂ), moebius A ∈ S.Γ ∧ ∃ (t : T.Tet) (x : OpenTruncated) (a : Fin 4),
    1 / 2 < x.1 a ∧ A • str t x = X ∧ moebiusAtInfinity A (q t a) = V

namespace IsLifted

/-- A point has one label. -/
theorem label_unique (hL : IsLifted hI S str q) {X : Hyperbolic.UpperHalfSpace} {V V' : OnePoint ℂ}
    (h : IsLabel S str q X V) (h' : IsLabel S str q X V') : V = V' := by
  obtain ⟨A, hA, t, x, a, ha, hX, rfl⟩ := h
  obtain ⟨B, hB, t', y, b, hb, hX', rfl⟩ := h'
  obtain ⟨π, hy, hv⟩ := hL.exists_match hA hB (hX.trans hX'.symm)
  have hπ : π a = b := eq_of_half_lt (x := y) (by
    rw [hy, permTruncated_apply, Equiv.symm_apply_apply]; exact ha) hb
  rw [← hv a (by linarith), hπ]

/-- Labels are carried by the group. -/
theorem label_smul {X : Hyperbolic.UpperHalfSpace} {V : OnePoint ℂ} (h : IsLabel S str q X V)
    {B : SL(2, ℂ)} (hB : moebius B ∈ S.Γ) :
    IsLabel S str q (B • X) (moebiusAtInfinity B V) := by
  obtain ⟨A, hA, t, x, a, ha, rfl, rfl⟩ := h
  exact ⟨B * A, by rw [map_mul]; exact S.Γ.mul_mem hB hA, t, x, a, ha, mul_smul _ _ _,
    moebiusAtInfinity_mul _ _ _⟩

/-- The points with a label of a given kind form an open set. -/
theorem isOpen_label (hL : IsLifted hI S str q) (P : OnePoint ℂ → Prop) :
    IsOpen {X : Hyperbolic.UpperHalfSpace | ∃ V, IsLabel S str q X V ∧ P V} := by
  set O := {X : Hyperbolic.UpperHalfSpace | ∃ V, IsLabel S str q X V ∧ P V}
  have hcov := S.proj_isQuotientCoveringMap
  refine isOpen_iff_mem_nhds.2 fun Y hY => ?_
  obtain ⟨e, hYe, he⟩ := hcov.isCoveringMap.isLocalHomeomorph Y
  have hW : IsOpen (S.proj '' (O ∩ e.source)) := by
    refine (isOpen_iff_interiorPoint hI).2 fun t => ?_
    have e' : interiorPoint hI t ⁻¹' (S.proj '' (O ∩ e.source)) =
        ⋃ (A : SL(2, ℂ)) (a : Fin 4) (_ : moebius A ∈ S.Γ ∧ P (moebiusAtInfinity A (q t a))),
          {x : OpenTruncated | 1 / 2 < x.1 a} ∩ (fun x => A • str t x) ⁻¹' e.source := by
      ext x
      simp only [mem_preimage, mem_image, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨Z, ⟨⟨V, hZ, hP⟩, hZe⟩, hZx⟩
        obtain ⟨A, hA, t', x', a', ha', rfl, rfl⟩ := hZ
        obtain ⟨C, hC, hp, π, hx, hq⟩ := hL.exists_gluing
          ((hL.proj t' x').symm.trans ((S.proj_apply_of_mem hA _).symm.trans hZx))
        refine ⟨A * C⁻¹, π a', ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [map_mul, map_inv]
          exact S.Γ.mul_mem hA (S.Γ.inv_mem hC)
        · rwa [← hq a' (by linarith), moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
        · show 1 / 2 < x.1 (π a')
          rwa [hx, permTruncated_apply, Equiv.symm_apply_apply]
        · rwa [mem_preimage, ← hp, mul_smul, inv_smul_smul]
      · rintro ⟨A, a, ⟨hA, hP⟩, ha, hge⟩
        exact ⟨_, ⟨⟨_, ⟨A, hA, t, x, a, ha, rfl, rfl⟩, hP⟩, hge⟩,
          (S.proj_apply_of_mem hA _).trans (hL.proj t x)⟩
    rw [e']
    exact isOpen_iUnion fun A => isOpen_iUnion fun a => isOpen_iUnion fun _ =>
      (isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)).inter
        (e.open_source.preimage ((continuous_const_smul A).comp (hL.continuous t)))
  have hO : O ∩ e.source = e.source ∩ S.proj ⁻¹' (S.proj '' (O ∩ e.source)) := by
    ext Z
    refine ⟨fun h => ⟨h.2, mem_image_of_mem _ h⟩, fun ⟨hZ, Z', hZ', hZZ⟩ => ?_⟩
    rw [he] at hZZ
    rw [← e.injOn hZ'.2 hZ hZZ]
    exact hZ'
  have hopen : IsOpen (O ∩ e.source) := by
    rw [hO]
    exact e.open_source.inter (hW.preimage hcov.continuous)
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨hY, hYe⟩) inter_subset_left

/-- A compact part of the interior keeps away from the truncation triangles. -/
theorem exists_forall_lt (hL : IsLifted hI S str q) {C : Set (InteriorSpace T)}
    (hC : IsCompact C) :
    ∃ c < (2 / 3 : ℝ), ∀ t x, interiorPoint hI t x ∈ C → ∀ a, x.1 a < c := by
  let U : ℕ → Set (InteriorSpace T) := fun n =>
    {y | ∀ t x, interiorPoint hI t x = y → ∀ a, x.1 a < 2 / 3 - 1 / ((n : ℝ) + 1)}
  have hmem : ∀ n t x, interiorPoint hI t x ∈ U n ↔ ∀ a, x.1 a < 2 / 3 - 1 / ((n : ℝ) + 1) :=
    fun n t x => ⟨fun h => h t x rfl, fun h t' x' e a => by
      obtain ⟨-, -, -, π, rfl, -⟩ := hL.exists_gluing e
      simpa using h (π a)⟩
  obtain ⟨n, hn⟩ := hC.elim_directed_cover U (fun n => (isOpen_iff_interiorPoint hI).2 fun t => by
      rw [show interiorPoint hI t ⁻¹' U n = ⋂ a, {x : OpenTruncated | x.1 a <
        2 / 3 - 1 / ((n : ℝ) + 1)} by ext x; simpa using hmem n t x]
      exact isOpen_iInter_of_finite fun a =>
        isOpen_lt ((continuous_apply a).comp continuous_subtype_val) continuous_const)
    (fun y _ => by
      obtain ⟨t, x, rfl⟩ := exists_interiorPoint_eq hI y
      choose n hn using fun a => exists_nat_one_div_lt (sub_pos.2 (x.2.2 a))
      refine mem_iUnion.2 ⟨Finset.univ.sup n, (hmem _ t x).2 fun a => ?_⟩
      have h1 : (n a : ℝ) ≤ (Finset.univ.sup n : ℕ) := by
        exact_mod_cast Finset.le_sup (f := n) (Finset.mem_univ a)
      have h2 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n a : ℝ) + 1)
        (add_le_add_left h1 1)
      linarith [hn a])
    (directed_of_isDirected_le fun n m hnm y hy t x e a => (hy t x e a).trans_le (by
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        (add_le_add_left (Nat.cast_le.2 hnm : (n : ℝ) ≤ m) 1)
      linarith))
  exact ⟨2 / 3 - 1 / ((n : ℝ) + 1), by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith, fun t x hx => hn hx t x rfl⟩

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The points near a parabolic fixed point have this label.** -/
theorem exists_isLabel_cusp (hL : IsLifted hI S str q) (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) :
    ∃ c ≥ (1 : ℝ), ∀ (p : S.Cusp), ∀ X ∈ h.above hΓ c p, IsLabel S str q X p.1 := by
  have hK : IsCompact {x : OpenTruncated | ∀ a, x.1 a ≤ 1 / 2} := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    have e : Subtype.val '' {x : OpenTruncated | ∀ a, x.1 a ≤ 1 / 2} =
        stdSimplex ℝ (Fin 4) ∩ {p | ∀ a, p a ≤ 1 / 2} := by
      ext p
      refine ⟨?_, fun hp => ⟨⟨p, hp.1, fun a => (hp.2 a).trans_lt (by norm_num)⟩, hp.2, rfl⟩⟩
      rintro ⟨x, hx, rfl⟩
      exact ⟨x.2.1, hx⟩
    rw [e]
    refine (isCompact_stdSimplex ℝ (Fin 4)).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le (continuous_apply a) continuous_const
  obtain ⟨c, hc, hdisj⟩ := h.exists_forall_disjoint_deepCusp
    (isCompact_iUnion fun t => hK.image (continuous_interiorPoint hI t))
  refine ⟨c, hc, fun p => ?_⟩
  obtain ⟨hA, hAp⟩ := (h.exists_coord hΓ p).choose_spec
  set A := (h.exists_coord hΓ p).choose.1
  set i := (h.exists_coord hΓ p).choose.2
  have habove : h.above hΓ c p = (fun q : Hyperbolic.UpperHalfSpace => (A * g i) • q) ''
    {q | c < q.t} := rfl
  -- every point has a label
  have hlabel : ∀ X ∈ h.above hΓ c p, ∃ V, IsLabel S str q X V := by
    rintro X ⟨Y, hY, rfl⟩
    obtain ⟨t, x, hx⟩ := exists_interiorPoint_eq hI (S.proj (h.coord hΓ p • Y))
    obtain ⟨a, ha⟩ : ∃ a, 1 / 2 < x.1 a := by
      by_contra hle
      push Not at hle
      refine disjoint_left.1 (hdisj i) ⟨_, ⟨Y, hY, rfl⟩, rfl⟩ (mem_iUnion.2 ⟨t, x, hle, ?_⟩)
      rw [hx]
      show S.proj ((A * g i) • Y) = _
      rw [mul_smul]
      exact S.proj_apply_of_mem hA _
    obtain ⟨κ, hκ, e⟩ := S.proj_eq_iff_exists_mem.1 ((hL.proj t x).trans hx)
    obtain ⟨B, rfl⟩ := hΓ hκ
    exact ⟨_, B, hκ, t, x, a, ha, e, rfl⟩
  -- a parabolic element moves one point near the cusp to another
  obtain ⟨M, hM⟩ := hΓ (m i).2
  have hB : moebius (A * M * A⁻¹) ∈ S.Γ := by
    rw [map_mul, map_mul, map_inv, hM]
    exact S.Γ.mul_mem (S.Γ.mul_mem hA (m i).2) (S.Γ.inv_mem hA)
  have hshift : ∀ Y : Hyperbolic.UpperHalfSpace, moebius (A * M * A⁻¹) ((A * g i) • Y) =
      (A * g i) • UpperHalfSpace.shift (a i) Y := fun Y => by
    have e : M • g i • Y = g i • UpperHalfSpace.shift (a i) Y :=
      (DFunLike.congr_fun hM (g i • Y)).trans (h.shift_meridian i Y)
    show (A * M * A⁻¹) • (A * g i) • Y = _
    rw [mul_smul, mul_smul A (g i), inv_smul_smul, mul_smul, e, ← mul_smul]
  let Y : Hyperbolic.UpperHalfSpace := Hyperbolic.UpperHalfSpace.mk 0 (c + 1) (by linarith)
  have hY : c < Y.t := lt_add_one c
  have hX : (A * g i) • Y ∈ h.above hΓ c p := ⟨Y, hY, rfl⟩
  obtain ⟨V, hV⟩ := hlabel _ hX
  have hconst : ∀ X ∈ h.above hΓ c p, IsLabel S str q X V := fun X hX' => by
    obtain ⟨V', hV', rfl⟩ := IsPreconnected.subset_left_of_subset_union
      (hL.isOpen_label (· = V)) (hL.isOpen_label (· ≠ V))
      (disjoint_left.2 fun X ⟨V₁, h₁, e₁⟩ ⟨V₂, h₂, e₂⟩ => e₂ ((hL.label_unique h₂ h₁).trans e₁))
      (fun X hX => by
        obtain ⟨V', hV'⟩ := hlabel X hX
        exact (em (V' = V)).imp (fun e => ⟨V', hV', e⟩) fun e => ⟨V', hV', e⟩)
      ⟨_, hX, V, hV, rfl⟩ (isPreconnected_image_smul_setOf_lt_t (h.coord hΓ p) (by linarith)) hX'
    exact hV'
  have hfix : moebiusAtInfinity (A * M * A⁻¹) V = V :=
    hL.label_unique (label_smul hV hB) (hconst _ ⟨UpperHalfSpace.shift (a i) Y, hY,
      (hshift Y).symm⟩)
  have hVp : V = p.1 := (SiteCells.eq_of_shift_of_moebiusAtInfinity_eq
    (by simpa using (h.linearIndependent i).ne_zero 0) hshift hfix).trans hAp
  exact hVp ▸ hconst

/-- The lifts near a vertex are near a parabolic fixed point, its point at infinity. -/
theorem exists_forall_mem_above (hL : IsLifted hI S str q) (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (r : ℝ) :
    ∃ c < (2 / 3 : ℝ), ∀ t x a, c < x.1 a →
      ∃ p : S.Cusp, p.1 = q t a ∧ str t x ∈ h.above hΓ r p := by
  obtain ⟨c₀, -, hlabel⟩ := hL.exists_isLabel_cusp hΓ h
  obtain ⟨c, hc, hlt⟩ := hL.exists_forall_lt (h.isCompact_compl_iUnion_deepCusp (max r c₀))
  refine ⟨max c (1 / 2), max_lt hc (by norm_num), fun t x a ha => ?_⟩
  obtain ⟨ha₁, ha₂⟩ := max_lt_iff.1 ha
  obtain ⟨i, _, ⟨Y, hY, rfl⟩, hYx⟩ := mem_iUnion.1
    (not_notMem.1 fun hmem => (hlt t x hmem a).not_gt ha₁)
  obtain ⟨κ, hκ, e⟩ := S.proj_eq_iff_exists_mem.1 (hYx.trans (hL.proj t x).symm)
  obtain ⟨B, rfl⟩ := hΓ hκ
  let p : S.Cusp := ⟨moebiusAtInfinity (B * g i) ∞, h.isParabolicFixedPoint_centre hΓ hκ i⟩
  have hmem : ∀ r' < Y.t, str t x ∈ h.above hΓ r' p := fun r' hr' => by
    rw [h.above_eq hΓ r' hκ rfl]
    exact ⟨Y, hr', (mul_smul _ _ _).trans e⟩
  exact ⟨p, hL.label_unique (hlabel p _ (hmem _ ((le_max_right _ _).trans_lt hY)))
    ⟨1, by rw [map_one]; exact S.Γ.one_mem, t, x, a, ha₂, one_smul _ _, moebiusAtInfinity_one _⟩,
    hmem _ ((le_max_left _ _).trans_lt hY)⟩

end IsLifted

end FurtherNotions.UnorderedGluing
