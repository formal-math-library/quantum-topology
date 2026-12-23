/-
The complement of the cusp tori of an ideal triangulation.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Straighten
import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.Real.Sqrt

/-!
# The interior of an ideal triangulation

When all vertices are ideal, the space without its cusp tori is glued from the tetrahedra without
their truncation triangles.  The convex combination with the normalised square roots of the
barycentric coordinates is compatible with the gluings, keeps the centres, and moves the whole
space into this interior, so the inclusion is an isomorphism of fundamental groups at a centre.

## Main definitions

* `TuraevViro.IdealDeveloping.interiorPoint`: the points of the interior.
* `TuraevViro.IdealDeveloping.OpenStep`: the gluings of the open tetrahedra.
* `TuraevViro.IdealDeveloping.retract`: the map of the space into its interior.

## Main results

* `interiorPoint_eq_iff`, `eq_of_interiorPoint_eq`: the fibres.
* `isOpen_iff_interiorPoint`: the topology.
* `map_retract_comp_inclusion`, `map_inclusion_comp_retract`: inverse maps of fundamental groups.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace TuraevViro.IdealDeveloping

open GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)

variable (T) in
/-- The space without its cusp tori. -/
abbrev InteriorSpace : Type _ := ↥(⋃ h, T.cuspTorus h)ᶜ

/-- A point of an open tetrahedron as a point of the truncated one. -/
def toTruncated (t : T.Tet) (x : OpenTruncated) : truncatedTetrahedron (T.ideal t) :=
  ⟨x.1, x.2.1, fun a _ => (x.2.2 a).le⟩

/-- The point of the space of a point of an open tetrahedron. -/
def spacePoint (t : T.Tet) (x : OpenTruncated) : M :=
  T.homeo (Quot.mk _ ⟨t, toTruncated t x⟩)

variable (T) in
/-- The truncated tetrahedra map onto the space as a quotient. -/
theorem isQuotientMap_homeo_mk : IsQuotientMap
    fun p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) => T.homeo (Quot.mk _ p) :=
  T.homeo.isQuotientMap.comp isQuotientMap_quot_mk

/-- A gluing keeps the point off all truncation triangles. -/
theorem glueStep_lt_iff {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (h : Relation.EqvGen (GlueStep T.side T.perm T.ideal) p q) :
    (∀ a, (p.2 : Fin 4 → ℝ) a < 2 / 3) ↔ ∀ a, (q.2 : Fin 4 → ℝ) a < 2 / 3 := by
  induction h with
  | rel p q h =>
    obtain ⟨f, -, -, -, hq⟩ := h
    rw [hq]
    exact ⟨fun h a => h _, fun h a => by simpa using h (T.perm f a)⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include hI in
/-- The points off the cusp tori are those of the open tetrahedra. -/
theorem mk_mem_iUnion_cuspTorus_iff (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) :
    T.homeo (Quot.mk _ ⟨t, p⟩) ∈ ⋃ h, T.cuspTorus h ↔ ∃ a, (p : Fin 4 → ℝ) a = 2 / 3 := by
  constructor
  · intro hp
    obtain ⟨h, t', q, a, -, -, ha, hq⟩ := Set.mem_iUnion.1 hp
    by_contra hne
    push Not at hne
    have hlt : ∀ b, (p : Fin 4 → ℝ) b < 2 / 3 := fun b => (p.2.2 b (hI t b)).lt_of_ne (hne b)
    exact ((glueStep_lt_iff (Quot.eq.1 (T.homeo.injective hq))).2 hlt a).ne ha
  · rintro ⟨a, ha⟩
    exact Set.mem_iUnion.2 ⟨T.cuspAt t a, t, p, a, hI t a, rfl, ha, rfl⟩

include hI in
theorem spacePoint_notMem (t : T.Tet) (x : OpenTruncated) :
    spacePoint t x ∉ ⋃ h, T.cuspTorus h := fun h =>
  let ⟨a, ha⟩ := (mk_mem_iUnion_cuspTorus_iff hI t _).1 h
  (x.2.2 a).ne ha

/-- The point of the interior of a point of an open tetrahedron. -/
def interiorPoint (t : T.Tet) (x : OpenTruncated) : InteriorSpace T :=
  ⟨spacePoint t x, spacePoint_notMem hI t x⟩

theorem continuous_spacePoint (t : T.Tet) : Continuous (spacePoint (T := T) t) :=
  T.homeo.continuous.comp (continuous_quot_mk.comp
    (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)))

theorem continuous_interiorPoint (t : T.Tet) : Continuous (interiorPoint hI t) :=
  (continuous_spacePoint t).subtype_mk _

theorem exists_interiorPoint_eq (y : InteriorSpace T) : ∃ t x, interiorPoint hI t x = y := by
  obtain ⟨⟨t, p⟩, hp⟩ := Quot.exists_rep (T.homeo.symm y.1)
  have hy : T.homeo (Quot.mk _ ⟨t, p⟩) = y.1 := by rw [hp, Homeomorph.apply_symm_apply]
  have hlt : ∀ a, (p : Fin 4 → ℝ) a < 2 / 3 := fun a => (p.2.2 a (hI t a)).lt_of_ne fun ha =>
    y.2 (hy ▸ (mk_mem_iUnion_cuspTorus_iff hI t p).2 ⟨a, ha⟩)
  exact ⟨t, ⟨p.1, p.2.1, hlt⟩, Subtype.ext hy⟩

variable (T) in
/-- One gluing step of the open tetrahedra. -/
def OpenStep (p q : T.Tet × OpenTruncated) : Prop :=
  ∃ f : T.Face, p.1 = (T.side (f, false)).1 ∧ p.2.1 (T.side (f, false)).2 = 0 ∧
    q.1 = (T.side (f, true)).1 ∧ q.2 = permTruncated (T.perm f) p.2

/-- The fibres of the open tetrahedra. -/
theorem interiorPoint_eq_iff {t t' : T.Tet} {x y : OpenTruncated} :
    interiorPoint hI t x = interiorPoint hI t' y ↔
      Relation.EqvGen (OpenStep T) (t, x) (t', y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : Relation.EqvGen (GlueStep T.side T.perm T.ideal)
        ⟨t, toTruncated t x⟩ ⟨t', toTruncated t' y⟩ :=
      Quot.eq.1 (T.homeo.injective (congrArg Subtype.val h))
    suffices H : ∀ p q, Relation.EqvGen (GlueStep T.side T.perm T.ideal) p q →
        ∀ (hp : ∀ a, (p.2 : Fin 4 → ℝ) a < 2 / 3) (hq : ∀ a, (q.2 : Fin 4 → ℝ) a < 2 / 3),
          Relation.EqvGen (OpenStep T) (p.1, ⟨p.2.1, p.2.2.1, hp⟩) (q.1, ⟨q.2.1, q.2.2.1, hq⟩) from
      H _ _ h' x.2.2 y.2.2
    intro p q h
    induction h with
    | rel p q h =>
      intro hp hq
      obtain ⟨f, h1, h2, h3, h4⟩ := h
      exact .rel _ _ ⟨f, h1, h2, h3, Subtype.ext h4⟩
    | refl => exact fun _ _ => .refl _
    | symm _ _ _ ih => exact fun hp hq => .symm _ _ (ih hq hp)
    | trans p q r hpq _ ih ih' =>
      intro hp hr
      have hq := (glueStep_lt_iff hpq).1 hp
      exact .trans _ _ _ (ih hp hq) (ih' hq hr)
  · suffices H : ∀ p q, Relation.EqvGen (OpenStep T) p q →
        interiorPoint hI p.1 p.2 = interiorPoint hI q.1 q.2 from H _ _ h
    intro p q h
    induction h with
    | rel p q h =>
      obtain ⟨f, h1, h2, h3, h4⟩ := h
      refine Subtype.ext (congrArg T.homeo (Quot.sound ⟨f, h1, h2, h3, ?_⟩))
      show q.2.1 = _
      rw [h4]
      rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A point with positive coordinates is glued to no other. -/
theorem eq_of_interiorPoint_eq {t t' : T.Tet} {x y : OpenTruncated} (hx : ∀ a, 0 < x.1 a)
    (h : interiorPoint hI t x = interiorPoint hI t' y) : t = t' ∧ x = y := by
  suffices H : ∀ p q, Relation.EqvGen (OpenStep T) p q →
      ((∀ a, 0 < p.2.1 a) ∨ ∀ a, 0 < q.2.1 a) → p = q from
    Prod.mk.injEq _ _ _ _ ▸ H _ _ ((interiorPoint_eq_iff hI).1 h) (Or.inl hx)
  intro p q h
  induction h with
  | rel p q h =>
    obtain ⟨f, -, h2, -, h4⟩ := h
    rintro (hp | hq)
    · exact absurd h2 (hp _).ne'
    · refine absurd ?_ (hq (T.perm f (T.side (f, false)).2)).ne'
      rw [h4]
      simpa using h2
  | refl => exact fun _ => rfl
  | symm _ _ _ ih => exact fun hpq => (ih hpq.symm).symm
  | trans p q r _ _ ih ih' =>
    rintro (hp | hr)
    · have e := ih (Or.inl hp)
      exact e.trans (ih' (Or.inl (e ▸ hp)))
    · have e := ih' (Or.inr hr)
      exact (ih (Or.inr (e ▸ hr))).trans e

include hI in
theorem isClosed_iUnion_cuspTorus : IsClosed (⋃ h, T.cuspTorus h) := by
  refine (isQuotientMap_homeo_mk T).isClosed_preimage.1 (isClosed_sigma_iff.2 fun t => ?_)
  refine (congrArg IsClosed (?_ : _ = ⋃ a : Fin 4,
    {p : truncatedTetrahedron (T.ideal t) | (p : Fin 4 → ℝ) a = 2 / 3})).mpr
    (isClosed_iUnion_of_finite fun a =>
      isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const)
  ext p
  simp only [mem_preimage, mk_mem_iUnion_cuspTorus_iff hI, mem_iUnion, mem_ofPred_eq]

/-- The open tetrahedra give the topology of the interior. -/
theorem isOpen_iff_interiorPoint {U : Set (InteriorSpace T)} :
    IsOpen U ↔ ∀ t, IsOpen (interiorPoint hI t ⁻¹' U) := by
  refine ⟨fun h t => h.preimage (continuous_interiorPoint hI t), fun h => ?_⟩
  have hX : IsOpen ((⋃ h, T.cuspTorus h)ᶜ : Set M) := (isClosed_iUnion_cuspTorus hI).isOpen_compl
  rw [hX.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
  refine (isQuotientMap_homeo_mk T).isOpen_preimage.1 (isOpen_sigma_iff.2 fun t => ?_)
  have hlt : IsOpen {p : truncatedTetrahedron (T.ideal t) | ∀ a, (p : Fin 4 → ℝ) a < 2 / 3} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun a =>
      isOpen_lt ((continuous_apply a).comp continuous_subtype_val) continuous_const
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 (h t)
  have e : Sigma.mk t ⁻¹' ((fun p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) =>
      T.homeo (Quot.mk _ p)) ⁻¹' (Subtype.val '' U)) =
      {p : truncatedTetrahedron (T.ideal t) | ∀ a, (p : Fin 4 → ℝ) a < 2 / 3} ∩
        Subtype.val ⁻¹' W := by
    ext p
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨y, hy, hyp⟩
      have hlt : ∀ a, (p : Fin 4 → ℝ) a < 2 / 3 := fun a => (p.2.2 a (hI t a)).lt_of_ne fun ha =>
        y.2 (hyp ▸ (mk_mem_iUnion_cuspTorus_iff hI t p).2 ⟨a, ha⟩)
      have h' : (⟨p.1, p.2.1, hlt⟩ : OpenTruncated) ∈ interiorPoint hI t ⁻¹' U := by
        rw [mem_preimage]
        exact (Subtype.ext hyp.symm : interiorPoint hI t ⟨p.1, p.2.1, hlt⟩ = y) ▸ hy
      rw [← hWU] at h'
      exact ⟨hlt, h'⟩
    · rintro ⟨hlt, hpW⟩
      have h' : (⟨p.1, p.2.1, hlt⟩ : OpenTruncated) ∈ Subtype.val ⁻¹' W := hpW
      rw [hWU] at h'
      exact ⟨_, h', rfl⟩
  refine (congrArg IsOpen e).mpr ?_
  exact hlt.inter (hW.preimage continuous_subtype_val)

/-- The normalised square roots of barycentric coordinates. -/
def rootPoint (x : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  √(x a) / ∑ b, √(x b)

theorem sum_sqrt_pos {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) : 0 < ∑ b, √(x b) := by
  obtain ⟨a, ha⟩ : ∃ a, 0 < x a := by
    by_contra h
    push Not at h
    linarith [hx.2, Finset.sum_nonpos fun a (_ : a ∈ Finset.univ) => h a]
  exact Finset.sum_pos' (fun b _ => Real.sqrt_nonneg _)
    ⟨a, Finset.mem_univ a, Real.sqrt_pos.2 ha⟩

theorem rootPoint_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hle : ∀ a, x a ≤ 2 / 3) : rootPoint x ∈ openTruncated := by
  have hs := sum_sqrt_pos hx
  refine ⟨⟨fun a => div_nonneg (Real.sqrt_nonneg _) hs.le, ?_⟩, fun a => ?_⟩
  · simp only [rootPoint, ← Finset.sum_div]
    exact div_self hs.ne'
  rw [rootPoint, div_lt_iff₀ hs]
  have h1 : ∀ (s : Finset (Fin 4)), √(∑ b ∈ s, x b) ≤ ∑ b ∈ s, √(x b) := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | @insert c s hc ih =>
      rw [Finset.sum_insert hc, Finset.sum_insert hc]
      refine (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun b _ => Real.sqrt_nonneg _))).2 ?_
      nlinarith [Real.sq_sqrt (hx.1 c), Real.sqrt_nonneg (x c), Real.sqrt_nonneg (∑ b ∈ s, x b),
        Real.sq_sqrt (Finset.sum_nonneg fun b (_ : b ∈ s) => hx.1 b),
        pow_le_pow_left₀ (Real.sqrt_nonneg _) ih 2]
  have h2 := h1 (Finset.univ.erase a)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), Finset.sum_erase_eq_sub (Finset.mem_univ a),
    hx.2] at h2
  have h3 : √(x a) < 2 * √(1 - x a) := by
    rw [Real.sqrt_lt' (by have := Real.sqrt_pos.2 (by linarith [hle a] : 0 < 1 - x a); positivity),
      mul_pow, Real.sq_sqrt (by linarith [hle a])]
    linarith [hle a]
  linarith

theorem rootPoint_comp (x : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) (a : Fin 4) :
    rootPoint (x ∘ π.symm) a = rootPoint x (π.symm a) := by
  simp only [rootPoint, Function.comp_apply]
  rw [Equiv.sum_comp π.symm fun b => √(x b)]

/-- The deformation of a truncated tetrahedron into the open one. -/
def rootMix (s : I) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun a => (1 - (s : ℝ)) * x a + s * rootPoint x a

theorem rootMix_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hle : ∀ a, x a ≤ 2 / 3) (s : I) :
    rootMix s x ∈ stdSimplex ℝ (Fin 4) ∧ (∀ a, rootMix s x a ≤ 2 / 3) ∧
      ((0 : ℝ) < s ∨ (∀ a, x a < 2 / 3) → ∀ a, rootMix s x a < 2 / 3) := by
  obtain ⟨s, hs0, hs1⟩ := s
  have hr := rootPoint_mem hx hle
  refine ⟨⟨fun a => ?_, ?_⟩, fun a => ?_, fun h a => ?_⟩ <;> simp only [rootMix]
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 hs1) (hx.1 a)) (mul_nonneg hs0 (hr.1.1 a))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hr.1.2]
    ring
  · nlinarith [hle a, hr.2 a]
  · rcases eq_or_lt_of_le hs0 with h0 | h0
    · rcases h with h | h
      · exact absurd h0 h.ne
      · simp [← h0, h a]
    · nlinarith [hle a, hr.2 a]

theorem continuous_rootMix :
    Continuous fun p : I × ↥{x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4)} => rootMix p.1 p.2.1 := by
  refine continuous_pi fun a => ?_
  have hx : ∀ b, Continuous fun p : I × ↥{x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4)} => p.2.1 b :=
    fun b => (continuous_apply b).comp (continuous_subtype_val.comp continuous_snd)
  have hs : Continuous fun p : I × ↥{x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4)} => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub hs).mul (hx a)).add (hs.mul ((hx a).sqrt.div
    (continuous_finsetSum _ fun b _ => (hx b).sqrt) fun p => (sum_sqrt_pos p.2.2).ne'))

include hI in
theorem rootMix_mem_truncated (s : I) (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) :
    rootMix s p.2.1 ∈ truncatedTetrahedron (T.ideal p.1) :=
  let h := rootMix_mem p.2.2.1 (fun a => p.2.2.2 a (hI p.1 a)) s
  ⟨h.1, fun a _ => h.2.1 a⟩

/-- The deformation of the space. -/
def deform (s : I) (y : M) : M :=
  T.homeo (Quot.lift (fun p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) =>
    Quot.mk (GlueStep T.side T.perm T.ideal) ⟨p.1, ⟨rootMix s p.2.1, rootMix_mem_truncated hI s p⟩⟩)
    (fun p q ⟨f, h1, h2, h3, h4⟩ => Quot.sound ⟨f, h1,
      by simp [rootMix, rootPoint, h2], h3, funext fun a => by
        simp only [Function.comp_apply, rootMix, h4, rootPoint_comp]⟩)
    (T.homeo.symm y))

theorem deform_mk (s : I) (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) :
    deform hI s (T.homeo (Quot.mk _ ⟨t, p⟩)) =
      T.homeo (Quot.mk _ ⟨t, ⟨rootMix s p.1, rootMix_mem_truncated hI s ⟨t, p⟩⟩⟩) := by
  refine congrArg T.homeo ?_
  show Quot.lift _ _ (T.homeo.symm (T.homeo _)) = _
  exact congrArg (Quot.lift _ _) (T.homeo.symm_apply_apply _)

theorem continuous_deform : Continuous fun p : I × M => deform hI p.1 p.2 := by
  refine (isQuotientMap_homeo_mk T).continuous_lift_prod_right ?_
  rw [← ((Homeomorph.prodComm I _).trans Homeomorph.sigmaProdDistrib).symm.comp_continuous_iff']
  refine continuous_sigma fun t => ?_
  show Continuous fun q : truncatedTetrahedron (T.ideal t) × I =>
    deform hI q.2 (T.homeo (Quot.mk _ ⟨t, q.1⟩))
  simp only [deform_mk]
  exact T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
    (Continuous.subtype_mk (continuous_rootMix.comp (continuous_snd.prodMk
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) fun q => q.1.2.1))) _)))

/-- The point of a tetrahedron with equal coordinates. -/
def middle : OpenTruncated :=
  ⟨fun _ => 1 / 4, ⟨fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩

theorem spacePoint_middle (t : T.Tet) : spacePoint t middle = T.centre t :=
  congrArg T.homeo (congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
    (Subtype.ext (funext fun b => by simp [toTruncated, middle, towardsSide])))))

/-- The deformation starts at the identity. -/
theorem deform_zero (y : M) : deform hI 0 y = y := by
  obtain ⟨⟨t, p⟩, rfl⟩ := (isQuotientMap_homeo_mk T).surjective y
  refine (deform_mk hI 0 t p).trans (congrArg T.homeo (congrArg (Quot.mk _) ?_))
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun a => by simp [rootMix])))

/-- The deformation keeps the interior. -/
theorem deform_mem_interior {s : I} {y : M} (h : (0 : ℝ) < s ∨ y ∉ ⋃ h, T.cuspTorus h) :
    deform hI s y ∉ ⋃ h, T.cuspTorus h := by
  obtain ⟨⟨t, p⟩, rfl⟩ := (isQuotientMap_homeo_mk T).surjective y
  rw [deform_mk, mk_mem_iUnion_cuspTorus_iff hI]
  rintro ⟨a, ha⟩
  refine ((rootMix_mem p.2.1 (fun a => p.2.2 a (hI t a)) s).2.2 ?_ a).ne ha
  refine h.imp id fun h b => (p.2.2 b (hI t b)).lt_of_ne fun hb => h ?_
  exact (mk_mem_iUnion_cuspTorus_iff hI t p).2 ⟨b, hb⟩

/-- The deformation keeps the centres. -/
theorem deform_centre (s : I) (t : T.Tet) : deform hI s (T.centre t) = T.centre t := by
  rw [← spacePoint_middle, spacePoint, deform_mk]
  refine congrArg T.homeo (congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))))
  funext a
  have h : √(1 / 4 : ℝ) ≠ 0 := by positivity
  simp only [rootMix, rootPoint, toTruncated, middle, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The map of the space into its interior. -/
def retract : C(M, InteriorSpace T) :=
  ⟨fun y => ⟨deform hI 1 y, deform_mem_interior hI (Or.inl one_pos)⟩,
    ((continuous_deform hI).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

variable (T) in
/-- The inclusion of the interior. -/
def inclusion : C(InteriorSpace T, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable (x₀ : InteriorSpace T) {t₀ : T.Tet} (h₀ : x₀.1 = T.centre t₀)

include h₀ in
theorem retract_eq : retract hI x₀.1 = x₀ := Subtype.ext <| by
  show deform hI 1 x₀.1 = x₀.1
  rw [h₀, deform_centre]

/-- **The inclusion of the interior has a left inverse on fundamental groups.** -/
theorem map_retract_comp_inclusion (p : FundamentalGroup (InteriorSpace T) x₀) :
    FundamentalGroup.mapOfEq (retract hI) (retract_eq hI x₀ h₀)
      (FundamentalGroup.map (inclusion T) x₀ p) = p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    refine (FundamentalGroup.mapOfEq_apply (retract hI) (retract_eq hI x₀ h₀) _).trans ?_
    refine Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.symm ?_⟩
    exact
      { toFun := fun q => ⟨deform hI q.1 (γ q.2).1, deform_mem_interior hI (Or.inr (γ q.2).2)⟩
        continuous_toFun := ((continuous_deform hI).comp (continuous_fst.prodMk
          (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))).subtype_mk _
        map_zero_left := fun u => Subtype.ext (deform_zero hI _)
        map_one_left := fun u => rfl
        prop' := fun s u hu => by
          refine Subtype.ext ?_
          rcases hu with rfl | rfl <;> simp [h₀, deform_centre] }

/-- **The inclusion of the interior has a right inverse on fundamental groups.** -/
theorem map_inclusion_comp_retract (p : FundamentalGroup M x₀.1) :
    FundamentalGroup.map (inclusion T) x₀
      (FundamentalGroup.mapOfEq (retract hI) (retract_eq hI x₀ h₀) p) = p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    show FundamentalGroup.map (inclusion T) x₀ _ = _
    rw [show FundamentalGroup.mapOfEq (retract hI) (retract_eq hI x₀ h₀)
        (Path.Homotopic.Quotient.mk γ) = _ from FundamentalGroup.mapOfEq_apply _ _ _]
    refine Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.symm ?_⟩
    exact
      { toFun := fun q => deform hI q.1 (γ q.2)
        continuous_toFun :=
          (continuous_deform hI).comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
        map_zero_left := fun u => deform_zero hI _
        map_one_left := fun u => rfl
        prop' := fun s u hu => by
          rcases hu with rfl | rfl <;> simp [h₀, deform_centre] }

end TuraevViro.IdealDeveloping
