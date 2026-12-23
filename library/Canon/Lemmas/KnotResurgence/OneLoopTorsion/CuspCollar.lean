/-
The collar of the cusp tori.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Interior
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# The collar of the cusp tori

The points with a coordinate above `1/2` form an open collar of the cusp tori.  It retracts onto
them by setting that coordinate to `2/3` and scaling the others.  The tori are closed and
disjoint, so a connected set in their union lies on one of them.

## Main results

* `TuraevViro.IdealDeveloping.exists_collarRetraction`: the retraction.
* `TuraevViro.IdealDeveloping.forall_mem_cuspTorus`: connected sets stay on one torus.
-/

noncomputable section

open Set Topology

namespace TuraevViro.IdealDeveloping

open GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

variable (T) in
/-- The points with a coordinate above one half. -/
def collar : Set M :=
  {y | ∃ (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)),
    (∃ a, 1 / 2 < (p : Fin 4 → ℝ) a) ∧ T.homeo (Quot.mk _ ⟨t, p⟩) = y}

/-- The retraction in the coordinates of a tetrahedron. -/
def collarPoint (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun b => if 1 / 2 < x b then 2 / 3 else x b / (3 * ∑ c, if 1 / 2 < x c then 0 else x c)

theorem collarPoint_comp (x : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    collarPoint (x ∘ π.symm) = collarPoint x ∘ π.symm := by
  funext b
  simp only [collarPoint, Function.comp_apply]
  rw [Equiv.sum_comp π.symm fun c => if 1 / 2 < x c then 0 else x c]

theorem sum_collar_rest {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {a : Fin 4}
    (ha : 1 / 2 < x a) :
    (∑ c, if 1 / 2 < x c then 0 else x c) = 1 - x a ∧ ∀ b ≠ a, ¬1 / 2 < x b := by
  have hb : ∀ b ≠ a, ¬1 / 2 < x b := fun b hb h => by
    have h2 : x a + x b ≤ ∑ c, x c := by
      rw [← Finset.sum_pair hb.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => hx.1 c
    rw [hx.2] at h2
    linarith
  refine ⟨?_, hb⟩
  have e : (∑ c, if 1 / 2 < x c then 0 else x c) = ∑ c ∈ Finset.univ.erase a, x c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos ha, zero_add]
    exact Finset.sum_congr rfl fun c hc => if_neg (hb c (Finset.ne_of_mem_erase hc))
  rw [e, Finset.sum_erase_eq_sub (Finset.mem_univ a), hx.2]

/-- The retraction fixes the truncation triangles and lands in them. -/
theorem collarPoint_mem {I : Fin 4 → Prop} {x : Fin 4 → ℝ} (hx : x ∈ truncatedTetrahedron I)
    {a : Fin 4} (ha : 1 / 2 < x a) (hle : x a ≤ 2 / 3) :
    collarPoint x ∈ truncatedTetrahedron I ∧ collarPoint x a = 2 / 3 := by
  obtain ⟨hs, hb⟩ := sum_collar_rest hx.1 ha
  have hpos : 0 < 3 * (1 - x a) := by linarith
  have hle' : ∀ b ≠ a, x b ≤ 1 - x a := fun b hb => by
    rw [← hx.1.2, ← Finset.sum_erase_eq_sub (Finset.mem_univ a)]
    exact Finset.single_le_sum (fun c _ => hx.1.1 c) (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)
  refine ⟨⟨⟨fun b => ?_, ?_⟩, fun b _ => ?_⟩, by simp only [collarPoint, if_pos ha]⟩
  · simp only [collarPoint, hs]
    split_ifs
    · norm_num
    · exact div_nonneg (hx.1.1 b) hpos.le
  · simp only [collarPoint, hs]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos ha,
      Finset.sum_congr rfl fun c hc => if_neg (hb c (Finset.ne_of_mem_erase hc)),
      ← Finset.sum_div, Finset.sum_erase_eq_sub (Finset.mem_univ a), hx.1.2]
    rw [show (1 - x a) / (3 * (1 - x a)) = 1 / 3 by
      rw [div_mul_cancel_right₀ (by linarith : (1 - x a) ≠ 0), one_div]]
    norm_num
  · simp only [collarPoint, hs]
    split_ifs with h
    · exact le_rfl
    · rw [div_le_iff₀ hpos]
      have := hle' b fun e => h (e ▸ ha)
      linarith

theorem collarPoint_of_eq {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {a : Fin 4}
    (ha : x a = 2 / 3) : collarPoint x = x := by
  have ha' : 1 / 2 < x a := by rw [ha]; norm_num
  obtain ⟨hs, hb⟩ := sum_collar_rest hx ha'
  funext b
  simp only [collarPoint, hs]
  by_cases h : b = a
  · rw [h, if_pos ha', ha]
  · rw [if_neg (hb b h), ha]
    norm_num

/-- A gluing keeps a coordinate above one half. -/
theorem glueStep_half_iff {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (h : Relation.EqvGen (GlueStep T.side T.perm T.ideal) p q) :
    (∃ a, 1 / 2 < (p.2 : Fin 4 → ℝ) a) ↔ ∃ a, 1 / 2 < (q.2 : Fin 4 → ℝ) a := by
  induction h with
  | rel p q h =>
    obtain ⟨f, -, -, -, hq⟩ := h
    rw [hq]
    exact ⟨fun ⟨a, ha⟩ => ⟨T.perm f a, by simpa using ha⟩, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem preimage_collar :
    (fun p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) => T.homeo (Quot.mk _ p)) ⁻¹' collar T =
      {p | ∃ a, 1 / 2 < (p.2 : Fin 4 → ℝ) a} := by
  ext p
  exact ⟨fun ⟨t, q, h, e⟩ => (glueStep_half_iff (Quot.eq.1 (T.homeo.injective e))).1 h,
    fun h => ⟨p.1, p.2, h, rfl⟩⟩

theorem isOpen_collar : IsOpen (collar T) := by
  rw [← (isQuotientMap_homeo_mk T).isOpen_preimage, preimage_collar]
  refine isOpen_sigma_iff.2 fun t => ?_
  show IsOpen {x : truncatedTetrahedron (T.ideal t) | ∃ a, 1 / 2 < (x : Fin 4 → ℝ) a}
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun a =>
    isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)

variable (hI : ∀ t a, T.ideal t a)

include hI in
/-- **The collar retracts onto the cusp tori.** -/
theorem exists_collarRetraction :
    ∃ r : C(↥(collar T), ↥(⋃ h, T.cuspTorus h)),
      ∀ (y : ↥(collar T)) (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)),
        T.homeo (Quot.mk _ ⟨t, p⟩) = y.1 →
        ∀ q : truncatedTetrahedron (T.ideal t), (q : Fin 4 → ℝ) = collarPoint p →
          (r y).1 = T.homeo (Quot.mk _ ⟨t, q⟩) := by
  classical
  set π := fun p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) => T.homeo (Quot.mk _ p)
  have hπ := (isQuotientMap_homeo_mk T).restrictPreimage_isOpen (s := collar T) isOpen_collar
  have hmem : ∀ p : π ⁻¹' collar T, collarPoint (p.1.2 : Fin 4 → ℝ) ∈
      truncatedTetrahedron (T.ideal p.1.1) ∧ ∃ a, collarPoint (p.1.2 : Fin 4 → ℝ) a = 2 / 3 := by
    intro p
    obtain ⟨a, ha⟩ : p.1 ∈ {p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) |
      ∃ a, 1 / 2 < (p.2 : Fin 4 → ℝ) a} := (preimage_collar (T := T)).subset p.2
    exact ⟨(collarPoint_mem p.1.2.2 ha (p.1.2.2.2 a (hI _ a))).1, a,
      (collarPoint_mem p.1.2.2 ha (p.1.2.2.2 a (hI _ a))).2⟩
  let G : π ⁻¹' collar T → ↥(⋃ h, T.cuspTorus h) := fun p =>
    ⟨π ⟨p.1.1, ⟨_, (hmem p).1⟩⟩, (mk_mem_iUnion_cuspTorus_iff hI _ _).2 (hmem p).2⟩
  have hinv : ∀ p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t),
      Relation.EqvGen (GlueStep T.side T.perm T.ideal) p q →
      ∀ hp hq, G ⟨p, hp⟩ = G ⟨q, hq⟩ := by
    intro p q h
    induction h with
    | rel p q h =>
      intro hp hq
      obtain ⟨f, h1, h2, h3, h4⟩ := h
      refine Subtype.ext (congrArg T.homeo (Quot.sound ⟨f, h1, ?_, h3, ?_⟩))
      · show collarPoint _ _ = 0
        simp only [collarPoint, h2, zero_div]
        norm_num
      · show collarPoint (q.2 : Fin 4 → ℝ) = _
        rw [h4, collarPoint_comp]
    | refl => exact fun _ _ => rfl
    | symm _ _ _ ih => exact fun hp hq => (ih hq hp).symm
    | trans p q r hpq _ ih ih' =>
      intro hp hr
      have hq : q ∈ π ⁻¹' collar T := by
        rw [preimage_collar] at hp ⊢
        exact (glueStep_half_iff hpq).1 hp
      exact (ih hp hq).trans (ih' hq hr)
  have hfac : Function.FactorsThrough G ((collar T).restrictPreimage π) := fun p q h =>
    hinv _ _ (Quot.eq.1 (T.homeo.injective (congrArg Subtype.val h))) p.2 q.2
  have hGc : Continuous G := by
    refine Continuous.subtype_mk (T.homeo.continuous.comp (continuous_quot_mk.comp ?_)) _
    refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨a, ha⟩ : p.1 ∈ {p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) |
      ∃ a, 1 / 2 < (p.2 : Fin 4 → ℝ) a} := (preimage_collar (T := T)).subset p.2
    set t := p.1.1
    -- near the point the same coordinate is large
    let U : Set (π ⁻¹' collar T) := Subtype.val ⁻¹'
      (Sigma.mk t '' {x : truncatedTetrahedron (T.ideal t) | 1 / 2 < (x : Fin 4 → ℝ) a})
    have hlarge : IsOpen {x : truncatedTetrahedron (T.ideal t) | 1 / 2 < (x : Fin 4 → ℝ) a} :=
      isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)
    have hU : IsOpen U :=
        (isOpenMap_sigmaMk (σ := fun t : T.Tet =>
        truncatedTetrahedron (T.ideal t)) (i := t) _ hlarge).preimage continuous_subtype_val
    have hpU : p ∈ U := ⟨p.1.2, ha, rfl⟩
    let φ : truncatedTetrahedron (T.ideal t) → Fin 4 → ℝ := fun x b =>
      if b = a then 2 / 3 else (x : Fin 4 → ℝ) b / (3 * (1 - (x : Fin 4 → ℝ) a))
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hpU)
    rw [continuousOn_iff_continuous_restrict]
    let V : Type _ := {x : truncatedTetrahedron (T.ideal t) // 1 / 2 < (x : Fin 4 → ℝ) a}
    have he : ∀ u : U, ∃ x : V, u.1.1 = ⟨t, x.1⟩ := fun u => by
      obtain ⟨x, hx, e⟩ := u.2
      exact ⟨⟨x, hx⟩, e.symm⟩
    choose x hx using he
    have hxc : Continuous x := by
      refine continuous_induced_rng.2 ((IsEmbedding.sigmaMk
        (σ := fun t : T.Tet =>
            truncatedTetrahedron (T.ideal t)) (i := t)).isInducing.continuous_iff.2 ?_)
      exact (continuous_subtype_val.comp continuous_subtype_val).congr fun u => hx u
    have hm : ∀ v : V, collarPoint (v.1 : Fin 4 → ℝ) ∈ truncatedTetrahedron (T.ideal t) :=
      fun v => (collarPoint_mem v.1.2 v.2 (v.1.2.2 a (hI t a))).1
    have hVc : Continuous fun v : V => (⟨collarPoint (v.1 : Fin 4 → ℝ), hm v⟩ :
        truncatedTetrahedron (T.ideal t)) := by
      refine Continuous.subtype_mk ?_ _
      have e : (fun v : V => collarPoint (v.1 : Fin 4 → ℝ)) = fun v => φ v.1 := funext fun v => by
        funext b
        obtain ⟨hs, hb⟩ := sum_collar_rest v.1.2.1 v.2
        simp only [collarPoint, φ, hs]
        by_cases h : b = a
        · rw [h, if_pos v.2, if_pos rfl]
        · rw [if_neg (hb b h), if_neg h]
      rw [e]
      refine continuous_pi fun b => ?_
      have hc : ∀ c, Continuous fun v : V => (v.1 : Fin 4 → ℝ) c := fun c =>
        (continuous_apply c).comp (continuous_subtype_val.comp continuous_subtype_val)
      simp only [φ]
      split_ifs
      · exact continuous_const
      · refine (hc b).div (continuous_const.mul (continuous_const.sub (hc a))) fun v => ?_
        have := v.1.2.2 a (hI t a)
        linarith
    have hw := (continuous_sigmaMk (σ := fun t : T.Tet => truncatedTetrahedron (T.ideal t))
      (i := t)).comp (hVc.comp hxc)
    refine hw.congr fun u => ?_
    obtain ⟨⟨⟨t', y⟩, hy⟩, hu⟩ := u
    simp only [Function.comp_apply]
    have e := hx ⟨⟨⟨t', y⟩, hy⟩, hu⟩
    generalize x ⟨⟨⟨t', y⟩, hy⟩, hu⟩ = v at e ⊢
    obtain ⟨v, hv⟩ := v
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    cases eq_of_heq e
    rfl
  let R : C(↥(π ⁻¹' collar T), ↥(collar T)) := ⟨(collar T).restrictPreimage π, hπ.continuous⟩
  have hR : IsQuotientMap R := hπ
  refine ⟨hR.lift ⟨G, hGc⟩ hfac, fun y t p hy q hq => ?_⟩
  have hp : (⟨t, p⟩ : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) ∈ π ⁻¹' collar T := by
    show T.homeo (Quot.mk _ ⟨t, p⟩) ∈ collar T
    rw [hy]
    exact y.2
  obtain rfl : (collar T).restrictPreimage π ⟨⟨t, p⟩, hp⟩ = y := Subtype.ext hy
  rw [show hR.lift ⟨G, hGc⟩ hfac ((collar T).restrictPreimage π ⟨⟨t, p⟩, hp⟩) = G ⟨⟨t, p⟩, hp⟩ from
    congrFun (congrArg DFunLike.coe (hR.lift_comp ⟨G, hGc⟩ hfac)) ⟨⟨t, p⟩, hp⟩]
  exact congrArg (fun x => T.homeo (Quot.mk _ ⟨t, x⟩)) (Subtype.ext hq.symm)

/-- A gluing keeps the cusp of a truncation triangle. -/
theorem glueStep_cusp_iff {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (h : Relation.EqvGen (GlueStep T.side T.perm T.ideal) p q) (k : T.Cusp) :
    (∃ a, (p.2 : Fin 4 → ℝ) a = 2 / 3 ∧ T.cuspAt p.1 a = k) ↔
      ∃ a, (q.2 : Fin 4 → ℝ) a = 2 / 3 ∧ T.cuspAt q.1 a = k := by
  induction h with
  | rel p q h =>
    obtain ⟨f, h1, h2, h3, h4⟩ := h
    have key : ∀ a, (p.2 : Fin 4 → ℝ) a = 2 / 3 →
        T.cuspAt q.1 (T.perm f a) = T.cuspAt p.1 a := fun a ha => by
      rw [h1, h3]
      have hne : a ≠ (T.side (f, false)).2 := fun e => by rw [e, h2] at ha; norm_num at ha
      exact (Quot.sound ⟨f, rfl, hne, rfl⟩).symm
    constructor
    · rintro ⟨a, ha, hk⟩
      exact ⟨T.perm f a, by rw [h4]; simpa using ha, (key a ha).trans hk⟩
    · rintro ⟨b, hb, hk⟩
      have hb' : (p.2 : Fin 4 → ℝ) ((T.perm f).symm b) = 2 / 3 := by rw [h4] at hb; exact hb
      refine ⟨_, hb', ?_⟩
      rw [← key _ hb', Equiv.apply_symm_apply, hk]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include hI in
theorem preimage_cuspTorus (k : T.Cusp) :
    (fun p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) => T.homeo (Quot.mk _ p)) ⁻¹'
        T.cuspTorus k =
      {p | ∃ a, (p.2 : Fin 4 → ℝ) a = 2 / 3 ∧ T.cuspAt p.1 a = k} := by
  ext p
  refine ⟨fun ⟨t, q, a, _, hk, ha, e⟩ =>
    (glueStep_cusp_iff (Quot.eq.1 (T.homeo.injective e)) k).1 ⟨a, ha, hk⟩,
    fun ⟨a, ha, hk⟩ => ⟨p.1, p.2, a, hI _ a, hk, ha, rfl⟩⟩

include hI in
theorem isClosed_cuspTorus (k : T.Cusp) : IsClosed (T.cuspTorus k) := by
  rw [← (isQuotientMap_homeo_mk T).isClosed_preimage, preimage_cuspTorus hI]
  refine isClosed_sigma_iff.2 fun t => ?_
  show IsClosed {x : truncatedTetrahedron (T.ideal t) |
    ∃ a, (x : Fin 4 → ℝ) a = 2 / 3 ∧ T.cuspAt t a = k}
  simp only [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun a => IsClosed.inter
    (isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const)
    isClosed_const

include hI in
theorem eq_of_mem_cuspTorus {y : M} {k k' : T.Cusp} (h : y ∈ T.cuspTorus k)
    (h' : y ∈ T.cuspTorus k') : k = k' := by
  obtain ⟨p, rfl⟩ := (isQuotientMap_homeo_mk T).surjective y
  obtain ⟨a, ha, rfl⟩ : p ∈ {p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) |
    ∃ a, (p.2 : Fin 4 → ℝ) a = 2 / 3 ∧ T.cuspAt p.1 a = k} := preimage_cuspTorus hI k ▸ h
  obtain ⟨b, hb, rfl⟩ : p ∈ {p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) |
    ∃ a, (p.2 : Fin 4 → ℝ) a = 2 / 3 ∧ T.cuspAt p.1 a = k'} := preimage_cuspTorus hI k' ▸ h'
  have ha' : 1 / 2 < (p.2 : Fin 4 → ℝ) a := by rw [ha]; norm_num
  by_contra hne
  exact (sum_collar_rest p.2.2.1 ha').2 b (fun e => hne (by rw [e])) (by rw [hb]; norm_num)

include hI in
/-- **A connected set in the cusp tori lies on one of them.** -/
theorem forall_mem_cuspTorus {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] (f : C(Z, M))
    (hf : ∀ x, ∃ k, f x ∈ T.cuspTorus k) {x₀ : Z} {k : T.Cusp} (h₀ : f x₀ ∈ T.cuspTorus k)
    (x : Z) : f x ∈ T.cuspTorus k := by
  have e : (f ⁻¹' T.cuspTorus k)ᶜ = ⋃ k' : {k' : T.Cusp // k' ≠ k}, f ⁻¹' T.cuspTorus k'.1 := by
    ext y
    simp only [mem_compl_iff, mem_preimage, mem_iUnion]
    refine ⟨fun hy => ?_, fun ⟨k', hy'⟩ hy => k'.2 (eq_of_mem_cuspTorus hI hy' hy)⟩
    obtain ⟨k', hk'⟩ := hf y
    exact ⟨⟨k', fun e => hy (e ▸ hk')⟩, hk'⟩
  have hopen : IsOpen (f ⁻¹' T.cuspTorus k) := by
    rw [← isClosed_compl_iff, e]
    exact isClosed_iUnion_of_finite fun k' => (isClosed_cuspTorus hI k'.1).preimage f.continuous
  have := IsClopen.eq_univ ⟨(isClosed_cuspTorus hI k).preimage f.continuous, hopen⟩ ⟨x₀, h₀⟩
  exact eq_univ_iff_forall.1 this x

end TuraevViro.IdealDeveloping

end
