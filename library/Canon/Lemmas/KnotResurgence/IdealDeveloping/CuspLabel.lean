/-
The developed collar of a cusp placed at infinity.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CuspCoordinates
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspCollar
import Canon.Lemmas.ThreeDIndex.EdgeLift

/-!
# Labels of the developed collar

A point of hyperbolic space over the collar of a cusp torus is labelled by that cusp and by the
null vector of the vertex near which it lies in the tetrahedron developed over it.  The label is
unique and locally constant.  A horoball at a cusp misses the points off the collars and is
connected, so all its points have one label.

## Main definitions

* `TuraevViro.IdealDeveloping.IsCollarLabel`: the labels.

## Main results

* `TuraevViro.IdealDeveloping.IsDevelopment.exists_normalised`: a vertex can be put at `∞`.
* `TuraevViro.IdealDeveloping.IsDevelopment.developed_shape`: the link of a vertex at `∞`.
* `TuraevViro.IdealDeveloping.IsDevelopment.exists_translation_ne_zero`: a translation at a cusp.
* `TuraevViro.IdealDeveloping.IsDevelopment.exists_isCollarLabel`: the horoball.
-/

noncomputable section

open Set Topology Complex
open Hyperbolic Hyperbolic.UpperHalfSpace
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_smul_left
  minkowskiPairing_smul_right minkowskiPairing_add_left minkowskiPairing_add_right edgeParameters)
open scoped MatrixGroups OnePoint

namespace TuraevViro.IdealDeveloping

open GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
  {hI : ∀ t a, T.ideal t a} {F : FittedDecoration T z} {S : CompleteStructure (InteriorSpace T)}
  {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

/-- At most one coordinate exceeds one half. -/
theorem eq_of_half_lt {x : OpenTruncated} {a b : Fin 4} (ha : 1 / 2 < x.1 a)
    (hb : 1 / 2 < x.1 b) : a = b :=
  by_contra fun h => (sum_collar_rest x.2.1 ha).2 b (Ne.symm h) hb

/-- A permutation of a point of a truncated tetrahedron is one. -/
theorem truncated_comp_mem (hJ : ∀ t a,
    T.ideal t a) {t t' : T.Tet} (q : truncatedTetrahedron (T.ideal t))
    (π : Equiv.Perm (Fin 4)) :
    (q : Fin 4 → ℝ) ∘ π ∈ truncatedTetrahedron (T.ideal t') :=
  ⟨⟨fun _ => q.2.1.1 _, (Equiv.sum_comp π (q : Fin 4 → ℝ)).trans q.2.1.2⟩,
    fun _ _ => q.2.2 _ (hJ _ _)⟩

/-- The translates that pass through one point differ by a gluing: it carries the decoration and
the cusp at every vertex of the support of the point and glues all points with that support. -/
theorem IsPlacement.exists_match (hG : IsPlacement hI F S G)
    (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1)
    {g g' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hg : g ∈ S.Γ)
    (hg' : g' ∈ S.Γ) {t t' : T.Tet} {x y : OpenTruncated}
    (h : g (G t (straighten (F.isDecoration t) x)) =
      g' (G t' (straighten (F.isDecoration t') y))) :
    ∃ π : Equiv.Perm (Fin 4), y = permTruncated π x ∧
      (∀ b, x.1 b ≠ 0 → linearOf (g' * G t') (F.vec t' (π b)) = linearOf (g * G t) (F.vec t b) ∧
        T.cuspAt t' (π b) = T.cuspAt t b) ∧
      ∀ (q : truncatedTetrahedron (T.ideal t)) (q' : truncatedTetrahedron (T.ideal t')),
        (∀ b, x.1 b = 0 → (q : Fin 4 → ℝ) b = 0) →
        (q' : Fin 4 → ℝ) = (q : Fin 4 → ℝ) ∘ π.symm →
        T.homeo (Quot.mk _ ⟨t', q'⟩) = T.homeo (Quot.mk _ ⟨t, q⟩) := by
  have hchain : ∀ p r, Relation.EqvGen (OpenStep T) p r → ∃ k ∈ S.Γ, ∃ π : Equiv.Perm (Fin 4),
      r.2 = permTruncated π p.2 ∧
      k (G p.1 (straighten (F.isDecoration p.1) p.2)) =
        G r.1 (straighten (F.isDecoration r.1) r.2) ∧
      (∀ b, p.2.1 b ≠ 0 →
        linearOf (k * G p.1) (F.vec p.1 b) = linearOf (G r.1) (F.vec r.1 (π b)) ∧
          T.cuspAt r.1 (π b) = T.cuspAt p.1 b) ∧
      ∀ (q : truncatedTetrahedron (T.ideal p.1)) (q' : truncatedTetrahedron (T.ideal r.1)),
        (∀ b, p.2.1 b = 0 → (q : Fin 4 → ℝ) b = 0) →
        (q' : Fin 4 → ℝ) = (q : Fin 4 → ℝ) ∘ π.symm →
        T.homeo (Quot.mk _ ⟨r.1, q'⟩) = T.homeo (Quot.mk _ ⟨p.1, q⟩) := by
    intro p r hpr
    induction hpr with
    | rel p r h =>
      obtain ⟨f, h1, h2, h3, h4⟩ := h
      obtain ⟨γ, hγ, -, hmap⟩ := hG.exists_crossing f (hsign f)
      obtain ⟨pt, px⟩ := p
      obtain ⟨rt, rx⟩ := r
      subst h1 h3 h4
      refine ⟨γ, hγ, T.perm f, rfl, ?_, fun b hb => ?_, fun q q' hq he => ?_⟩
      · exact apply_straighten_eq (f := γ * G _) _ _ fun a ha => hmap a fun e => ha (e ▸ h2)
      · have hb' : b ≠ (T.side (f, false)).2 := fun e => hb (e ▸ h2)
        exact ⟨hmap b hb', (Quot.sound ⟨f, rfl, hb', rfl⟩).symm⟩
      · exact congrArg T.homeo (Quot.sound ⟨f, rfl, hq _ h2, rfl, he⟩).symm
    | refl p =>
      refine ⟨1, S.Γ.one_mem, Equiv.refl _, ?_, rfl, fun b _ => ⟨by rw [one_mul]; rfl, rfl⟩,
        fun q q' _ he => ?_⟩
      · exact Subtype.ext (funext fun b => rfl)
      · rw [show q' = q from Subtype.ext he]
    | symm p r _ ih =>
      obtain ⟨k, hk, π, hx, hp, hv, hq⟩ := ih
      have hx' : ∀ b, r.2.1 b = p.2.1 (π.symm b) := fun b => by rw [hx]; rfl
      refine ⟨k⁻¹, S.Γ.inv_mem hk, π.symm, Subtype.ext (funext fun b => ?_), ?_, fun b hb => ?_,
        fun q q' hq0 he => ?_⟩
      · rw [permTruncated_apply, Equiv.symm_symm, hx', Equiv.symm_apply_apply]
      · rw [← hp, IsometryEquiv.inv_apply_self]
      · obtain ⟨e, ec⟩ := hv (π.symm b) (by rwa [← hx'])
        rw [Equiv.apply_symm_apply] at e ec
        refine ⟨?_, ec.symm⟩
        rw [linearOf_mul, LinearMap.comp_apply, ← e, ← LinearMap.comp_apply, ← linearOf_mul,
          inv_mul_cancel_left]
      · refine (hq q' q (fun b hb => ?_) ?_).symm
        · rw [he, Function.comp_apply, Equiv.symm_symm]
          exact hq0 _ (by rw [hx', Equiv.symm_apply_apply, hb])
        · rw [he]
          funext b
          simp
    | trans p r s _ _ ih ih' =>
      obtain ⟨k, hk, π, hx, hp, hv, hq⟩ := ih
      obtain ⟨l, hl, ρ, hy, hr, hw, hs⟩ := ih'
      have hx' : ∀ b, r.2.1 b = p.2.1 (π.symm b) := fun b => by rw [hx]; rfl
      refine ⟨l * k, S.Γ.mul_mem hl hk, π.trans ρ, Subtype.ext (funext fun b => ?_), ?_,
        fun b hb => ?_, fun q q' hq0 he => ?_⟩
      · rw [hy, permTruncated_apply, hx']
        rfl
      · rw [IsometryEquiv.mul_apply, hp, hr]
      · obtain ⟨e, ec⟩ := hv b hb
        obtain ⟨e', ec'⟩ := hw (π b) (by rwa [hx', Equiv.symm_apply_apply])
        refine ⟨?_, ec'.trans ec⟩
        rw [Equiv.trans_apply, ← e', linearOf_mul (f := l) (g := G r.1), LinearMap.comp_apply, ← e,
          ← LinearMap.comp_apply, ← linearOf_mul, mul_assoc]
      · let m : truncatedTetrahedron (T.ideal r.1) := ⟨_, truncated_comp_mem hI q π.symm⟩
        refine (hs m q' (fun b hb => ?_) ?_).trans (hq q m hq0 rfl)
        · exact hq0 _ (by rw [← hx', hb])
        · rw [he]
          rfl
  have heq : interiorPoint hI t x = interiorPoint hI t' y := by
    rw [← hG, ← hG, ← S.proj_apply_of_mem hg, h, S.proj_apply_of_mem hg']
  obtain ⟨k, hk, π, hx, hp, hv, hq⟩ := hchain _ _ ((interiorPoint_eq_iff hI).1 heq)
  simp only at hp hx hv hq
  have hgk : g = g' * k := by
    have h1 : (k⁻¹ * g'⁻¹ * g) (G t (straighten (F.isDecoration t) x)) =
        G t (straighten (F.isDecoration t) x) := by
      simp only [IsometryEquiv.mul_apply, h, IsometryEquiv.inv_apply_self]
      rw [← hp, IsometryEquiv.inv_apply_self]
    have h2 := S.free _ (S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem hk) (S.Γ.inv_mem hg')) hg) _ h1
    rwa [← mul_inv_rev, inv_mul_eq_one, eq_comm] at h2
  refine ⟨π, hx, fun b hb => ⟨?_, (hv b hb).2⟩, hq⟩
  rw [hgk, linearOf_mul (f := g'), LinearMap.comp_apply, ← (hv b hb).1, ← LinearMap.comp_apply,
    ← linearOf_mul, mul_assoc]

variable (F S G) in
/-- `X` lies in the developed collar of the cusp `k` at the null vector `V`. -/
def IsCollarLabel (X : Hyperbolic.UpperHalfSpace) (k : T.Cusp) (V : Fin 4 → ℝ) : Prop :=
  ∃ g ∈ S.Γ, ∃ (t : T.Tet) (x : OpenTruncated) (a : Fin 4), 1 / 2 < x.1 a ∧
    g (G t (straighten (F.isDecoration t) x)) = X ∧ T.cuspAt t a = k ∧
      linearOf (g * G t) (F.vec t a) = V

/-- A point has one label. -/
theorem IsPlacement.label_unique (hG : IsPlacement hI F S G)
    (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1) {X : Hyperbolic.UpperHalfSpace}
    {k k' : T.Cusp} {V V' : Fin 4 → ℝ} (h : IsCollarLabel F S G X k V)
    (h' : IsCollarLabel F S G X k' V') : k = k' ∧ V = V' := by
  obtain ⟨g, hg, t, x, a, ha, hX, rfl, rfl⟩ := h
  obtain ⟨g', hg', t', y, b, hb, hX', rfl, rfl⟩ := h'
  obtain ⟨π, hy, hv, -⟩ := hG.exists_match hsign hg hg' (hX.trans hX'.symm)
  have hπ : π a = b := eq_of_half_lt (x := y) (by
    rw [hy, permTruncated_apply, Equiv.symm_apply_apply]; exact ha) hb
  obtain ⟨e, ec⟩ := hv a (by linarith)
  rw [hπ] at e ec
  exact ⟨ec.symm, e.symm⟩

/-- The points with a label of a given kind form an open set. -/
theorem IsPlacement.isOpen_label (hG : IsPlacement hI F S G)
    (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1) (P : T.Cusp → (Fin 4 → ℝ) → Prop) :
    IsOpen {X : Hyperbolic.UpperHalfSpace | ∃ k V, IsCollarLabel F S G X k V ∧ P k V} := by
  set A := {X : Hyperbolic.UpperHalfSpace | ∃ k V, IsCollarLabel F S G X k V ∧ P k V}
  have hcov := S.proj_isQuotientCoveringMap
  refine isOpen_iff_mem_nhds.2 fun Y hY => ?_
  obtain ⟨e, hYe, he⟩ := hcov.isCoveringMap.isLocalHomeomorph Y
  have hW : IsOpen (S.proj '' (A ∩ e.source)) := by
    refine (isOpen_iff_interiorPoint hI).2 fun t => ?_
    have e' : interiorPoint hI t ⁻¹' (S.proj '' (A ∩ e.source)) =
        ⋃ (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (a : Fin 4)
          (_ : g ∈ S.Γ ∧ P (T.cuspAt t a) (linearOf (g * G t) (F.vec t a))),
          {x : OpenTruncated | 1 / 2 < x.1 a} ∩
            (fun x => g (G t (straighten (F.isDecoration t) x))) ⁻¹' e.source := by
      ext x
      simp only [mem_preimage, mem_image, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨Z, ⟨⟨k, V, hL, hP⟩, hZe⟩, hZx⟩
        obtain ⟨g, hg, t', x', a', ha', hZ, rfl, rfl⟩ := hL
        obtain ⟨k, hk⟩ := hcov.apply_eq_iff_mem_orbit.1 (hZx.trans (hG t x).symm)
        have hk' : k.1 (G t (straighten (F.isDecoration t) x)) = Z := hk
        obtain ⟨π, hx, hv, -⟩ := hG.exists_match hsign hg k.2 (hZ.trans hk'.symm)
        obtain ⟨e₁, ec⟩ := hv a' (by linarith)
        refine ⟨k.1, π a', ⟨k.2, by rwa [e₁, ec]⟩, ?_, ?_⟩
        · show 1 / 2 < x.1 (π a')
          rw [hx, permTruncated_apply, Equiv.symm_apply_apply]
          exact ha'
        · show k.1 (G t (straighten (F.isDecoration t) x)) ∈ e.source
          rwa [hk']
      · rintro ⟨g, a, ⟨hg, hP⟩, ha, hge⟩
        exact ⟨_, ⟨⟨_, _, ⟨g, hg, t, x, a, ha, rfl, rfl, rfl⟩, hP⟩, hge⟩,
          by rw [S.proj_apply_of_mem hg, hG]⟩
    rw [e']
    exact isOpen_iUnion fun g => isOpen_iUnion fun a => isOpen_iUnion fun _ =>
      (isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)).inter
        (e.open_source.preimage
          (g.continuous.comp ((G t).continuous.comp (continuous_straighten _))))
  have hA : A ∩ e.source = e.source ∩ S.proj ⁻¹' (S.proj '' (A ∩ e.source)) := by
    ext Z
    refine ⟨fun h => ⟨h.2, mem_image_of_mem _ h⟩, fun ⟨hZ, Z', hZ', hZZ⟩ => ?_⟩
    rw [he] at hZZ
    rw [← e.injOn hZ'.2 hZ hZZ]
    exact hZ'
  have hopen : IsOpen (A ∩ e.source) := by
    rw [hA]
    exact e.open_source.inter (hW.preimage hcov.continuous)
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨hY, hYe⟩) inter_subset_left

/-- **A vertex of a development can be put at `∞`.** -/
theorem IsDevelopment.exists_normalised (hD : IsDevelopment hI F S G) (t₀ : T.Tet) (a₀ : Fin 4) :
    ∃ (S' : CompleteStructure (InteriorSpace T))
      (G' : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (c : ℝ),
      0 < c ∧ IsDevelopment hI F S' G' ∧
        linearOf (G' t₀) (F.vec t₀ a₀) = c • nullVector ∞ := by
  obtain ⟨B, hB⟩ := hD.mem t₀
  have hne : a₀ ≠ Equiv.swap 0 1 a₀ ∨ a₀ ≠ Equiv.swap 2 3 a₀ := by
    revert a₀; decide
  obtain ⟨b, hb⟩ : ∃ b, a₀ ≠ b := hne.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨Q, hQ, -⟩ := exists_moebiusAtInfinity_eq
    ((moebiusAtInfinity_injective B).ne
      ((idealVertices_injective (F.ne_zero t₀) (F.ne_one t₀)).ne hb))
  obtain ⟨S', hΓ, -, hproj⟩ := exists_conjugate_structure S (moebius Q⁻¹)
  obtain ⟨κ, hκ, hκe⟩ := exists_smul_nullVector (Q⁻¹ * B) (idealVertices (z t₀) a₀)
  refine ⟨S', fun t => moebius Q⁻¹ * G t, F.scale t₀ a₀ * κ, mul_pos (F.scale_pos _ _) hκ,
    ⟨fun t x => (hproj _).trans (hD.isPlacement t x), ?_, fun t => ?_⟩, ?_⟩
  · rw [hΓ]
    rintro _ ⟨g, hg, rfl⟩
    exact mul_mem (mul_mem ⟨_, rfl⟩ (hD.group_le hg)) (inv_mem ⟨_, rfl⟩)
  · exact mul_mem ⟨_, rfl⟩ (hD.mem t)
  · show linearOf (moebius Q⁻¹ * G t₀) (F.vec t₀ a₀) = _
    rw [← hB, ← map_mul, linearOf_moebius, FittedDecoration.vec, map_smul, hκe, smul_smul,
      moebiusAtInfinity_mul, ← hQ, moebiusAtInfinity_inv_apply]

/-- A vertex at a cusp is carried onto each other vertex at it. -/
theorem IsPlacement.exists_carry (hG : IsPlacement hI F S G)
    (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1) {t t₀ : T.Tet} {a a₀ : Fin 4}
    (h : T.cuspAt t a = T.cuspAt t₀ a₀) :
    ∃ k ∈ S.Γ, linearOf (k * G t) (F.vec t a) = linearOf (G t₀) (F.vec t₀ a₀) := by
  suffices H : ∀ p q, Relation.EqvGen T.VertexStep p q →
      ∃ k ∈ S.Γ, linearOf (k * G p.1) (F.vec p.1 p.2) = linearOf (G q.1) (F.vec q.1 q.2) from
    H (t, a) (t₀, a₀) (Quot.eq.1 h)
  intro p q hpq
  induction hpq with
  | rel p q h =>
    obtain ⟨f, h1, h2, rfl⟩ := h
    obtain ⟨γ, hγ, -, hmap⟩ := hG.exists_crossing f (hsign f)
    obtain ⟨pt, pa⟩ := p
    subst h1
    exact ⟨γ, hγ, hmap pa h2⟩
  | refl => exact ⟨1, S.Γ.one_mem, by rw [one_mul]⟩
  | symm p q _ ih =>
    obtain ⟨k, hk, e⟩ := ih
    refine ⟨k⁻¹, S.Γ.inv_mem hk, ?_⟩
    rw [linearOf_mul, LinearMap.comp_apply, ← e, ← LinearMap.comp_apply, ← linearOf_mul,
      inv_mul_cancel_left]
  | trans p q r _ _ ih ih' =>
    obtain ⟨k, hk, e⟩ := ih
    obtain ⟨l, hl, e'⟩ := ih'
    refine ⟨l * k, S.Γ.mul_mem hl hk, ?_⟩
    rw [← e', linearOf_mul (f := l) (g := G q.1), LinearMap.comp_apply, ← e,
      ← LinearMap.comp_apply, ← linearOf_mul, mul_assoc]

variable {t : T.Tet} {a : Fin 4} {f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  {c : ℝ}

/-- The height weights of the vertices off `∞` are positive. -/
theorem planeWeight_pos (hc : 0 < c) (hU : linearOf f (F.vec t a) = c • nullVector ∞) {b : Fin 4}
    (hb : b ≠ a) : 0 < planeWeight (linearOf f (F.vec t b)) := by
  have h : 0 < c * minkowskiPairing (linearOf f (F.vec t b)) (nullVector ∞) := by
    rw [← minkowskiPairing_smul_right, ← hU, minkowskiPairing_linearOf]
    exact (F.isDecoration t).pos b a hb
  rw [planeWeight_eq]
  nlinarith [pos_of_mul_pos_right h hc.le]

/-- A sum of height weights is positive. -/
theorem sum_planeWeight_pos (hc : 0 < c) (hU : linearOf f (F.vec t a) = c • nullVector ∞)
    {w : Fin 4 → ℝ} (hw : ∀ b, 0 ≤ w b) {b : Fin 4} (hb : b ≠ a) (h : 0 < w b) :
    0 < ∑ d, w d * planeWeight (linearOf f (F.vec t d)) := by
  refine Finset.sum_pos' (fun d _ => ?_) ⟨b, Finset.mem_univ b,
      mul_pos h (planeWeight_pos hc hU hb)⟩
  rcases eq_or_ne d a with rfl | hd
  · rw [hU, planeWeight_infty, mul_zero]
  · exact mul_nonneg (hw d) (planeWeight_pos hc hU hd).le

/-- The sum of height weights at a point of the triangle is positive. -/
theorem sum_triangleWeight_pos (hc : 0 < c) (hU : linearOf f (F.vec t a) = c • nullVector ∞)
    {p : Fin 4 → ℝ} (hp : p ∈ triangle (T.ideal t) a) :
    0 < ∑ d, triangleWeight p d * planeWeight (linearOf f (F.vec t d)) := by
  obtain ⟨b, hb, hb'⟩ := triangle_exists_pos hp
  exact sum_planeWeight_pos hc hU (fun d => (triangleWeight_mem hp d).1) hb
    ((triangleWeight_mem hp b).1.lt_of_ne'
      ((triangleWeight_ne_zero_iff hp).2 ⟨hb'.ne', hb⟩))

/-- **The points over a point of the truncation triangle reach every great height.** -/
theorem exists_rayPoint (hc : 0 < c) (hU : linearOf f (F.vec t a) = c • nullVector ∞)
    {p : Fin 4 → ℝ} (hp : p ∈ triangle (T.ideal t) a) :
    ∃ H₁ > (0 : ℝ), ∀ H > H₁, ∃ x : OpenTruncated, 1 / 2 < x.1 a ∧
      (∀ b, x.1 b = 0 ↔ p b = 0) ∧
      (∃ ν : ℝ, 0 < ν ∧ ∀ b ≠ a, weight x b = ν * triangleWeight p b) ∧
      (f (straighten (F.isDecoration t) x)).t = H ∧
      (f (straighten (F.isDecoration t) x)).z =
        horizontalPoint (fun b => linearOf f (F.vec t b)) (triangleWeight p) := by
  set ω := triangleWeight p
  set W := ∑ d, ω d * planeWeight (linearOf f (F.vec t d)) with hWdef
  have hW : 0 < W := sum_triangleWeight_pos hc hU hp
  set C₀ := ∑ d, ω d • F.vec t d
  set B₀ := minkowskiPairing C₀ C₀
  have hC₀ : minkowskiPairing C₀ (F.vec t a) = c * W / 2 := by
    rw [← minkowskiPairing_linearOf (f := f), hU, minkowskiPairing_smul_right]
    have e : linearOf f C₀ = ∑ d, ω d • linearOf f (F.vec t d) := by simp [C₀]
    have e' := planeWeight_eq (linearOf f C₀)
    rw [e, planeWeight_sum, ← hWdef] at e'
    rw [e]
    linear_combination -(c / 2) * e'
  refine ⟨max 1 ((B₀ + 9 * (c * W)) / W ^ 2), lt_max_of_lt_left one_pos, fun H hH => ?_⟩
  have hH1 : 1 < H := (le_max_left _ _).trans_lt hH
  set N := (H ^ 2 * W ^ 2 - B₀) / (c * W) with hNdef
  have hN : 9 < N := by
    have h := (le_max_right _ _).trans_lt hH
    rw [div_lt_iff₀ (by positivity)] at h
    have hH2 : H * W ^ 2 ≤ H ^ 2 * W ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg W)
    rw [hNdef, lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨b₀, hb₀, hb₀'⟩ := triangle_exists_pos hp
  set w : Fin 4 → ℝ := fun d => if d = a then N else ω d with hwdef
  have hw : ∀ d, 0 ≤ w d := fun d => by
    simp only [w]
    split_ifs
    · linarith
    · exact (triangleWeight_mem hp d).1
  obtain ⟨x, ν, hν, hx⟩ := exists_weight_eq hw hb₀.symm (by simp only [w, if_pos]; linarith)
    (by
      simp only [w, if_neg hb₀]
      exact (triangleWeight_mem hp b₀).1.lt_of_ne'
        ((triangleWeight_ne_zero_iff hp).2 ⟨hb₀'.ne', hb₀⟩))
  have hxω : ∀ b ≠ a, weight x b = ν * ω b := fun b hb => by rw [hx b]; simp [w, hb]
  have hxa : weight x a = ν * N := by rw [hx a]; simp [w]
  refine ⟨x, ?_, fun b => ?_, ⟨ν, hν, hxω⟩, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have h1 : weight x a ≤ 3 := by
      rw [weight, div_le_iff₀ (by linarith)]
      linarith
    have hν3 : ν < 1 / 3 := by
      rw [hxa] at h1
      nlinarith
    have hsmall : ∀ b ≠ a, x.1 b < 1 / 6 := fun b hb => by
      have h2 : weight x b < 1 / 3 := by
        rw [hxω b hb]
        exact (mul_le_of_le_one_right hν.le (triangleWeight_mem hp b).2).trans_lt hν3
      rw [weight, div_lt_iff₀ (by linarith [x.2.2 b])] at h2
      linarith
    have hne : (Finset.univ.erase a).Nonempty := ⟨b₀, Finset.mem_erase.2 ⟨hb₀, Finset.mem_univ _⟩⟩
    have h3 : ∑ b ∈ Finset.univ.erase a, x.1 b < ∑ b ∈ Finset.univ.erase a, (1 / 6 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne fun b hb => hsmall b (Finset.ne_of_mem_erase hb)
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), x.2.1.2, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h3
    norm_num at h3
    linarith
  · rw [← weight_eq_zero_iff]
    rcases eq_or_ne b a with rfl | hb
    · rw [hxa]
      simp [hν.ne', hp.2, (show N ≠ 0 by linarith)]
    · rw [hxω b hb, mul_eq_zero, or_iff_right hν.ne', ← not_iff_not]
      exact (triangleWeight_ne_zero_iff hp).trans (and_iff_left hb)
  · have hsum : ∑ d, weight x d * planeWeight (linearOf f (F.vec t d)) = ν * W := by
      rw [hWdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rcases eq_or_ne d a with rfl | hd
      · simp [hU, planeWeight_infty]
      · rw [hxω d hd, mul_assoc]
    have hcomb : combination (F.vec t) x = ν • (C₀ + N • F.vec t a) := by
      rw [combination, show N • F.vec t a = ∑ d, (if d = a then N else 0) • F.vec t d by simp,
        ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← add_smul, smul_smul]
      rcases eq_or_ne d a with rfl | hd
      · simp [hxa, ω, triangleWeight_self hp]
      · simp [hxω d hd, hd]
    have ht := straighten_t (F.isDecoration t) f x
    rw [hsum, hcomb, minkowskiPairing_smul_left, minkowskiPairing_smul_right,
      minkowskiPairing_add_left, minkowskiPairing_add_right, minkowskiPairing_add_right,
      minkowskiPairing_smul_left, minkowskiPairing_smul_left, minkowskiPairing_smul_right,
      minkowskiPairing_smul_right, minkowskiPairing_comm (F.vec t a) C₀, hC₀,
      (F.isDecoration t).null] at ht
    have hN' : N * (c * W) = H ^ 2 * W ^ 2 - B₀ := div_mul_cancel₀ _ (by positivity)
    have hsq : (f (straighten (F.isDecoration t) x)).t ^ 2 = H ^ 2 := by
      refine mul_right_cancel₀ (show (ν * W) ^ 2 ≠ 0 by positivity) ?_
      linear_combination ht + ν ^ 2 * hN'
    exact (pow_left_inj₀ (f (straighten (F.isDecoration t) x)).t_pos.le (by linarith)
      two_ne_zero).1 hsq
  · rw [straighten_z]
    exact horizontalPoint_congr (by rw [hU, planeWeight_infty]) (by rw [hU, planeMoment_infty])
      hν.ne' hxω

/-- **The link of a vertex at `∞`**: the shape is the ratio of two of its sides. -/
theorem developed_shape (hf : f ∈ orientationPreserving) (hc : 0 < c)
    {π : Equiv.Perm (Fin 4)} (hπ : Equiv.Perm.sign π = 1) (hU : linearOf f (F.vec t (π 0)) = c •
      nullVector ∞) :
    let P : Fin 4 → ℂ := fun b =>
      planeMoment (linearOf f (F.vec t b)) / (planeWeight (linearOf f (F.vec t b)) : ℂ)
    P (π 1) ≠ P (π 2) ∧
      P (π 3) - P (π 1) =
        edgeParameters (z t) (leadingEdge π).parameterIndex * (P (π 2) - P (π 1)) := by
  intro P
  obtain ⟨A, rfl⟩ := hf
  have hpt : ∀ b ≠ π 0, moebiusAtInfinity A (idealVertices (z t) b) = (P b : OnePoint ℂ) := by
    intro b hb
    obtain ⟨κ, hκ, e⟩ := exists_smul_nullVector A (idealVertices (z t) b)
    have hpos := planeWeight_pos hc hU hb
    have e' : linearOf (moebius A) (F.vec t b) =
        (F.scale t b * κ) • nullVector (moebiusAtInfinity A (idealVertices (z t) b)) := by
      rw [linearOf_moebius, FittedDecoration.vec, map_smul, e, smul_smul]
    rw [e'] at hpos
    rcases eq_or_ne (moebiusAtInfinity A (idealVertices (z t) b)) ∞ with h | h
    · rw [h, planeWeight_infty] at hpos
      exact absurd hpos (lt_irrefl 0)
    · obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 h
      rw [← hv]
      refine congrArg _ ?_
      simp only [P, e', ← hv]
      rw [planeMoment_smul, planeWeight_smul,
        planeMoment_coe, planeWeight_coe, mul_one, mul_div_cancel_left₀]
      exact_mod_cast (mul_pos (F.scale_pos t b) hκ).ne'
  have h0 : moebiusAtInfinity A (idealVertices (z t) (π 0)) = ∞ := by
    obtain ⟨κ, hκ, e⟩ := exists_smul_nullVector A (idealVertices (z t) (π 0))
    rw [linearOf_moebius, FittedDecoration.vec, map_smul, e, smul_smul] at hU
    refine eq_of_nullVector_eq_smul (c := (F.scale t (π 0) * κ)⁻¹ * c) ?_
    rw [mul_smul, ← hU, smul_smul, inv_mul_cancel₀ (mul_pos (F.scale_pos _ _) hκ).ne', one_smul]
  have hinj : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → P (π i) ≠ P (π j) := fun i j hi hj hij e =>
    π.injective.ne hij (idealVertices_injective (F.ne_zero t) (F.ne_one t)
      (moebiusAtInfinity_injective A (by
        rw [hpt _ (π.injective.ne hi), hpt _ (π.injective.ne hj), e])))
  refine ⟨hinj 1 2 (by decide) (by decide) (by decide), ?_⟩
  have key : shapeParameter (idealVertices (z t) ∘ π) =
      shapeParameter ![∞, (P (π 1) : OnePoint ℂ), (P (π 2) : OnePoint ℂ),
        (P (π 3) : OnePoint ℂ)] := by
    rw [← shapeParameter_smul A (idealVertices (z t) ∘ π)]
    refine congrArg _ (funext fun j => ?_)
    show moebiusAtInfinity A (idealVertices (z t) (π j)) = _
    fin_cases j
    exacts [h0, hpt _ (π.injective.ne (by decide)), hpt _ (π.injective.ne (by decide)),
      hpt _ (π.injective.ne (by decide))]
  rw [shapeParameter_idealVertices (F.ne_zero _) (F.ne_one _), shapeParameter_infty, hπ] at key
  rw [Units.val_one, zpow_one] at key
  rw [key, div_mul_cancel₀]
  exact sub_ne_zero.2 (hinj 2 1 (by decide) (by decide) (by decide))

namespace IsDevelopment

variable {t₀ : T.Tet} {a₀ : Fin 4}

/-- **The group has a translation at every cusp**, as the link of a cusp has positive area. -/
theorem exists_translation_ne_zero (hD : IsDevelopment hI F S G) (hT : T.IsOrientedIdeal)
    (hc : 0 < c) (hU : linearOf (G t₀) (F.vec t₀ a₀) = c • nullVector ∞) :
    ∃ l ∈ translationLattice S, l ≠ 0 := by
  classical
  by_contra htriv
  push Not at htriv
  have hex : ∀ t a, ∃ k ∈ S.Γ, T.cuspAt t a = T.cuspAt t₀ a₀ →
      linearOf (k * G t) (F.vec t a) = c • nullVector ∞ := fun t a => by
    by_cases h : T.cuspAt t a = T.cuspAt t₀ a₀
    · obtain ⟨k, hk, e⟩ := hD.isPlacement.exists_carry hT.2 h
      exact ⟨k, hk, fun _ => e.trans hU⟩
    · exact ⟨1, S.Γ.one_mem, fun e => absurd e h⟩
  choose k hk hkU using hex
  let P : T.Tet → Fin 4 → Fin 4 → ℂ := fun t a b =>
    planeMoment (linearOf (k t a * G t) (F.vec t b)) /
      (planeWeight (linearOf (k t a * G t) (F.vec t b)) : ℂ)
  have hstep : ∀ t a b, a ≠ b → T.cuspAt t a = T.cuspAt t₀ a₀ → ∀ d ≠ b,
      P (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b d) = P t a d := by
    intro t a b hab ha d hd
    obtain ⟨γ, hγ, -, hmap⟩ := hD.isPlacement.exists_step hT.2 t b
    have ha' : T.cuspAt (T.neighbourSide t b).1 (T.gluingPerm t b a) = T.cuspAt t₀ a₀ :=
      (T.cuspAt_neighbourSide hab).trans ha
    set k' := k (T.neighbourSide t b).1 (T.gluingPerm t b a)
    have hfix : linearOf (k' * γ * (k t a)⁻¹) (c • nullVector ∞) = c • nullVector ∞ := by
      rw [← hkU t a ha, ← LinearMap.comp_apply, ← linearOf_mul, mul_assoc (k' * γ),
        inv_mul_cancel_left, mul_assoc, linearOf_mul (f := k'), LinearMap.comp_apply,
        hmap a hab, ← LinearMap.comp_apply, ← linearOf_mul, hkU t a ha]
      exact hkU _ _ ha'
    obtain ⟨l, hl, e⟩ := exists_translation_eq S hD.group_le
      (S.Γ.mul_mem (S.Γ.mul_mem (hk _ _) hγ) (S.Γ.inv_mem (hk t a))) hc.ne' hfix
    rw [htriv l hl, translation_zero, mul_inv_eq_one] at e
    simp only [P]
    rw [← e, mul_assoc k' γ, linearOf_mul (f := k') (g := γ * G t), LinearMap.comp_apply,
      hmap d hd, ← LinearMap.comp_apply, ← linearOf_mul]
  let E : Type := {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1}
  let φ : T.Tet × E → ℝ := fun x => if T.cuspAt x.1 (x.2.1 0) = T.cuspAt t₀ a₀ then
    ((starRingEnd ℂ) (P x.1 (x.2.1 0) (x.2.1 2)) * P x.1 (x.2.1 0) (x.2.1 3)).im else 0
  let j : T.Tet × E → T.Tet × E := fun x => ((T.neighbourSide x.1 (x.2.1 1)).1,
    ⟨T.gluingPerm x.1 (x.2.1 1) * x.2.1 * Equiv.swap 2 3, by
      simp [hT.sign_gluingPerm, x.2.2]⟩)
  have hj1 : ∀ x, (j x).2.1 1 = (T.neighbourSide x.1 (x.2.1 1)).2 := fun x => by
    rw [← T.gluingPerm_apply_self]
    simp [j, Equiv.swap_apply_of_ne_of_ne]
  have hjj : Function.Involutive j := fun x => by
    have h := hj1 x
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (T.neighbourSide (j x).1 ((j x).2.1 1)).1 = x.1
      rw [h]
      exact congrArg Prod.fst (T.neighbourSide_neighbourSide x.1 (x.2.1 1))
    · show T.gluingPerm (j x).1 ((j x).2.1 1) * (j x).2.1 * Equiv.swap 2 3 = x.2.1
      rw [h]
      show T.gluingPerm (T.neighbourSide x.1 (x.2.1 1)).1 (T.neighbourSide x.1 (x.2.1 1)).2 * _ * _
        = _
      rw [T.gluingPerm_neighbourSide]
      ext i
      simp [j]
  have hneg : ∀ x, φ (j x) = -φ x := fun x => by
    have hab : x.2.1 0 ≠ x.2.1 1 := x.2.1.injective.ne (by decide)
    have h0 : (j x).2.1 0 = T.gluingPerm x.1 (x.2.1 1) (x.2.1 0) := by
      simp [j, Equiv.swap_apply_of_ne_of_ne]
    have h2 : (j x).2.1 2 = T.gluingPerm x.1 (x.2.1 1) (x.2.1 3) := by simp [j]
    have h3 : (j x).2.1 3 = T.gluingPerm x.1 (x.2.1 1) (x.2.1 2) := by simp [j]
    have hcu : T.cuspAt (j x).1 ((j x).2.1 0) = T.cuspAt x.1 (x.2.1 0) := by
      rw [h0]
      exact T.cuspAt_neighbourSide hab
    simp only [φ, hcu]
    split_ifs with h
    · rw [h0, h2, h3]
      show ((starRingEnd ℂ) (P (T.neighbourSide x.1 (x.2.1 1)).1 _ _) *
        P (T.neighbourSide x.1 (x.2.1 1)).1 _ _).im = _
      rw [hstep _ _ _ hab h _ (x.2.1.injective.ne (by decide)),
        hstep _ _ _ hab h _ (x.2.1.injective.ne (by decide))]
      simp [Complex.mul_im]
      ring
    · simp
  have hzero : ∑ x, φ x = 0 := by
    have := Equiv.sum_comp hjj.toPerm φ
    simp only [Function.Involutive.coe_toPerm, hneg, Finset.sum_neg_distrib] at this
    linarith
  have hρ : Equiv.Perm.sign (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) = 1 := by decide
  let ρ : E → E :=
      fun π => ⟨π.1 * (Equiv.swap 1 2 * Equiv.swap 2 3), by rw [map_mul, π.2, hρ, one_mul]⟩
  have hρb : Function.Bijective ρ := Finite.injective_iff_bijective.1 fun x y h =>
    Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
  have hshift : ∀ ψ : T.Tet × E → ℝ, ∑ x : T.Tet × E, ψ (x.1, ρ x.2) = ∑ x, ψ x := fun ψ =>
    (Function.bijective_id.prodMap hρb).sum_comp ψ
  have harea : ∑ x : T.Tet × E, (φ x + φ (x.1, ρ x.2) + φ (x.1, ρ (ρ x.2))) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hshift, hshift fun x : T.Tet × E =>
        φ (x.1, ρ x.2),
      hshift, hzero]
    ring
  have hval : ∀ x : T.Tet × E, T.cuspAt x.1 (x.2.1 0) = T.cuspAt t₀ a₀ →
      0 < φ x + φ (x.1, ρ x.2) + φ (x.1, ρ (ρ x.2)) := fun x h => by
    obtain ⟨hne, hr⟩ := developed_shape (t := x.1) (f := k x.1 (x.2.1 0) * G x.1)
      (mul_mem (hD.group_le (hk _ _)) (hD.mem _)) hc x.2.2 (hkU _ _ h)
    have e : ∀ i, (ρ x.2).1 i = x.2.1 ((Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) i) :=
        fun i => rfl
    have e' : ∀ i, (ρ (ρ x.2)).1 i =
        x.2.1 ((Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))
          ((Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) i)) :=
      fun i => rfl
    simp only [φ, e, e', show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 =
        0 by decide,
      show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide, if_pos h]
    set q := edgeParameters (z x.1) (leadingEdge x.2.1).parameterIndex
    set u := P x.1 (x.2.1 0) (x.2.1 1)
    set v := P x.1 (x.2.1 0) (x.2.1 2)
    set w := P x.1 (x.2.1 0) (x.2.1 3)
    have hw : w - u = q * (v - u) := hr
    calc (0 : ℝ) < normSq (v - u) * q.im :=
          mul_pos (normSq_pos.2 (sub_ne_zero.2 (Ne.symm hne))) (edgeParameters_im_pos (F.im_pos _)
              _)
      _ = ((starRingEnd ℂ) (v - u) * (w - u)).im := by
          rw [hw]
          simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
          ring
      _ = _ := by
          simp [Complex.mul_im]
          ring
  obtain ⟨π₀, hπ₀, hπa⟩ : ∃ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 ∧ π 0 = a₀ :=
    (by decide +kernel : ∀ a : Fin 4, ∃ π : Equiv.Perm (Fin 4),
      Equiv.Perm.sign π = 1 ∧ π 0 = a) a₀
  have hnn : ∀ x : T.Tet × E, 0 ≤ φ x + φ (x.1, ρ x.2) + φ (x.1, ρ (ρ x.2)) := fun x => by
    by_cases h : T.cuspAt x.1 (x.2.1 0) = T.cuspAt t₀ a₀
    · exact (hval x h).le
    · have e : (ρ x.2).1 0 = x.2.1 0 := by
        show x.2.1 ((Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0) = _
        rw [show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 0 by decide]
      have e' : (ρ (ρ x.2)).1 0 = x.2.1 0 := by
        show (ρ x.2).1 ((Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0) = _
        rw [show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 0 by decide, e]
      simp [φ, e, e', h]
  exact (Finset.sum_pos' (fun x _ => hnn x) ⟨(t₀, ⟨π₀, hπ₀⟩), Finset.mem_univ _,
    hval _ (by rw [hπa])⟩).ne' harea

/-- **A horoball at a cusp lies in the collar of its vertex.** -/
theorem exists_isCollarLabel (hD : IsDevelopment hI F S G) (hT : T.IsOrientedIdeal) (hc : 0 < c)
    (hU : linearOf (G t₀) (F.vec t₀ a₀) = c • nullVector ∞) :
    ∃ H₀ > (0 : ℝ), ∀ X : Hyperbolic.UpperHalfSpace, H₀ < X.t →
      IsCollarLabel F S G X (T.cuspAt t₀ a₀) (c • nullVector ∞) := by
  obtain ⟨l, hl, hl0⟩ := hD.exists_translation_ne_zero hT hc hU
  set K := ⋃ t, (fun x => G t (straighten (F.isDecoration t) x)) ''
    {x : OpenTruncated | ∀ a, x.1 a ≤ 1 / 2}
  have hK : IsCompact K := isCompact_iUnion fun t => by
    refine IsCompact.image ?_ ((G t).continuous.comp (continuous_straighten _))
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
  obtain ⟨r, hr, hav⟩ := exists_horoball_avoids S hK 1 (translationMatrix l)
    (by rw [one_mul, inv_one, mul_one, moebius_translationMatrix]; exact hl)
    rfl rfl hl0
  set H₀ := 1 / (2 * r)
  have hH₀ : 0 < H₀ := by positivity
  set B := {X : Hyperbolic.UpperHalfSpace | H₀ < X.t}
  have hBpre : IsPreconnected B := by
    have e : (fun p : Hyperbolic.UpperHalfSpace => (1 : SL(2, ℂ)) • p) '' {p | H₀ < p.t} = B := by
      simp [B]
    exact e ▸ isPreconnected_image_smul_setOf_lt_t 1 hH₀.le
  set U := c • nullVector ∞
  set A₁ := {X : Hyperbolic.UpperHalfSpace |
    ∃ k V, IsCollarLabel F S G X k V ∧ (k = T.cuspAt t₀ a₀ ∧ V = U)}
  set A₂ := {X : Hyperbolic.UpperHalfSpace |
    ∃ k V, IsCollarLabel F S G X k V ∧ ¬(k = T.cuspAt t₀ a₀ ∧ V = U)}
  have hcover : B ⊆ A₁ ∪ A₂ := fun X hX => by
    obtain ⟨t, x, hx⟩ := exists_interiorPoint_eq hI (S.proj X)
    obtain ⟨a, ha⟩ : ∃ a, 1 / 2 < x.1 a := by
      by_contra h
      push Not at h
      refine hav X ?_ ⟨_, mem_iUnion.2 ⟨t, x, h, rfl⟩, (hD.isPlacement t x).trans hx⟩
      rw [moebiusLinear_one, LinearMap.id_apply, pairing_sheetVector_infty,
        div_lt_iff₀ (mul_pos two_pos X.t_pos)]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * r)).1 (show 1 / (2 * r) < X.t from hX)
      linarith
    obtain ⟨g, hg⟩ := S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
      (hx.symm.trans (hD.isPlacement t x).symm)
    have hL : IsCollarLabel F S G X (T.cuspAt t a) (linearOf (g.1 * G t) (F.vec t a)) :=
      ⟨g.1, g.2, t, x, a, ha, hg, rfl, rfl⟩
    by_cases h : T.cuspAt t a = T.cuspAt t₀ a₀ ∧ linearOf (g.1 * G t) (F.vec t a) = U
    · exact Or.inl ⟨_, _, hL, h⟩
    · exact Or.inr ⟨_, _, hL, h⟩
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.2 fun X ⟨k, V, hL, hP⟩ ⟨k', V', hL', hP'⟩ => by
    obtain ⟨rfl, rfl⟩ := hD.isPlacement.label_unique hT.2 hL hL'
    exact hP' hP
  have hne : (B ∩ A₁).Nonempty := by
    obtain ⟨p, hp⟩ : (triangle (T.ideal t₀) a₀).Nonempty := by
      obtain ⟨b, hb⟩ : ∃ b, b ≠ a₀ := ⟨a₀ + 1, (by decide : ∀ a : Fin 4, a + 1 ≠ a) a₀⟩
      obtain ⟨p, hp, -⟩ := exists_triangle_point (I := T.ideal t₀) (a := a₀) (w := fun _ => 1)
        (fun _ => zero_le_one) hb one_pos
      exact ⟨p, hp⟩
    obtain ⟨H₁, -, hray⟩ := exists_rayPoint hc hU hp
    obtain ⟨x, hxa, -, -, hxt, -⟩ := hray (max H₁ H₀ + 1) (by linarith [le_max_left H₁ H₀])
    refine ⟨G t₀ (straighten (F.isDecoration t₀) x), ?_, _, _,
      ⟨1, S.Γ.one_mem, t₀, x, a₀, hxa, rfl, rfl, rfl⟩, rfl, by rw [one_mul, hU]⟩
    show H₀ < _
    rw [hxt]
    linarith [le_max_right H₁ H₀]
  refine ⟨H₀, hH₀, fun X hX => ?_⟩
  obtain ⟨k, V, hL, rfl, rfl⟩ := IsPreconnected.subset_left_of_subset_union
    (hD.isPlacement.isOpen_label hT.2 _) (hD.isPlacement.isOpen_label hT.2 _) hdisj hcover hne
    hBpre hX
  exact hL

end IsDevelopment

end TuraevViro.IdealDeveloping

end
