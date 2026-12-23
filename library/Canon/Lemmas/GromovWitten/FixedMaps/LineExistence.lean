/-
Regular differentials with values in a pulled back line bundle and given residues.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LineResidues
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# Differentials with given residues at the nodes

A map of a compact Riemann surface to the sphere is given such that every component is contracted
to `0` or `∞`, or has one point over each of them.  The maps that a circle fixes are of this kind.
The residues at the nodes of the regular differentials with values in the pull back of `O(-l)` are
all numbers that are orthogonal to the differences of the sections of the pull back of `O(l)`.

## Main definitions

* `GromovWitten.FixedMaps.HasEnds`: the maps of this kind.
* `GromovWitten.FixedMaps.endSection`: the sections of `O(n)` that do not vanish over `0`, or over
  `∞`.

## Main results

* `GromovWitten.FixedMaps.exists_lineResidues_eq`.
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y κ : Type*} [TopologicalSpace Y]

/-- Every component is contracted to `0` or `∞`, or has exactly one point over each of them. -/
def HasEnds (φ : Y → OnePoint ℂ) : Prop :=
  ∀ y, (∃ b, ∀ x ∈ connectedComponent y, φ x = framePole b) ∨
    ∀ b, ∃! x, x ∈ connectedComponent y ∧ φ x = framePole b

/-- The coordinates `z` and `1 / z` of the sphere, the first for the frame off `∞`. -/
def frameCoord (b : Bool) : OnePoint ℂ → ℂ :=
  if b then chartInfty else chartZero

theorem frameCoord_coe {c : ℂ} (hc : c ≠ 0) (b : Bool) :
    frameCoord b (c : OnePoint ℂ) = if b then c⁻¹ else c := by
  cases b
  · exact chartZero_coe c
  · change chartZero (sphereInv c) = c⁻¹
    rw [sphereInv_coe_of_ne hc, chartZero_coe]

/-- The coordinate vanishes at the pole of the other frame. -/
theorem frameCoord_framePole (b : Bool) : frameCoord b (framePole (!b)) = 0 := by
  cases b
  · exact chartZero_coe 0
  · change chartZero (sphereInv ∞) = 0
    rw [sphereInv_infty, chartZero_coe]

open scoped Classical in
/-- The section of the pull back of `O(n)` that is one in the frame `b` over the part `K`, and zero
over the other parts. -/
def endSection (φ : Y → OnePoint ℂ) (K : Set Y) (n : ℕ) (b b' : Bool) (y : Y) : ℂ :=
  if y ∈ K ∧ φ y ≠ framePole b' then if b' = b then 1 else frameCoord b' (φ y) ^ n else 0

variable [ChartedSpace ℂ Y] [RiemannSurface Y] {node : κ → Y × Y} {φ : Y → OnePoint ℂ}

omit [RiemannSurface Y] in
/-- The coordinates are holomorphic where they are defined. -/
theorem mdifferentiableAt_frameCoord (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) {b : Bool} {y : Y}
    (hb : φ y ≠ framePole b) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => frameCoord b (φ x)) y := by
  refine MDifferentiableAt.comp y ?_ (hφ y)
  cases b
  · exact mdifferentiableAt_atlas chartZero_mem_atlas (by
      rw [chartZero_source]
      exact OnePoint.ne_infty_iff_exists.1 hb)
  · refine mdifferentiableAt_atlas chartInfty_mem_atlas ?_
    rw [chartInfty_source]
    refine OnePoint.ne_infty_iff_exists.1 fun h => hb ?_
    rw [← sphereInv_sphereInv (φ y), h, sphereInv_infty]
    rfl

omit [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] in
/-- The section is one over one end and zero over the other. -/
theorem endSection_not {K : Set Y} {n : ℕ} (hn : n ≠ 0) {x : Y} (hx : x ∈ K) {c : Bool}
    (hc : φ x = framePole c) (b : Bool) :
    endSection φ K n b (!c) x = if (!c) = b then 1 else 0 := by
  have h1 : φ x ≠ framePole (!c) := by cases c <;> simp [hc, framePole]
  have h2 : frameCoord (!c) (framePole c) = 0 := by simpa using frameCoord_framePole (!c)
  rw [endSection, if_pos ⟨hx, h1⟩, hc, h2, zero_pow hn]

omit [RiemannSurface Y] in
theorem endSection_mem (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) {K : Set Y} (hK : IsClopen K) (n : ℕ)
    (b : Bool) : endSection φ K n b ∈ lineSections (Empty.elim : Empty → Y × Y) φ n := by
  classical
  refine ⟨fun b' y => ⟨fun h => ?_, fun h => if_neg fun h' => h'.2 h⟩, fun y c hc h => ?_,
    fun _ k => k.elim⟩
  · have hev : ∀ᶠ x in 𝓝 y, φ x ≠ framePole b' :=
      (isClosed_singleton.preimage hφ.continuous).isOpen_compl.mem_nhds (x := y) h
    by_cases hy : y ∈ K
    · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun x => if b' = b then (1 : ℂ) else frameCoord b' (φ x) ^ n) y := by
        split_ifs
        · exact mdifferentiableAt_const
        · exact (mdifferentiableAt_frameCoord hφ h).pow n
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hev, hK.isOpen.mem_nhds hy] with x hx hxK
      exact if_pos ⟨hxK, hx⟩
    · refine (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with x hx
      exact if_neg fun h' => hx h'.1
  · have h1 : ∀ b', (c : OnePoint ℂ) ≠ framePole b' := fun b' => by
      cases b' <;> simp [framePole, hc]
    by_cases hy : y ∈ K
    · cases b <;> simp [endSection, hy, h, h1, frameCoord_coe hc, hc]
    · simp [endSection, hy]

open scoped Classical in
/-- The section that is one over the part `K`, in the frames that are defined there. -/
def partSection (φ : Y → OnePoint ℂ) (K : Set Y) (b : Bool) (y : Y) : ℂ :=
  if y ∈ K ∧ φ y ≠ framePole b then 1 else 0

omit [RiemannSurface Y] in
theorem partSection_mem (hφ : Continuous φ) {K : Set Y} (hK : IsClopen K) {l : ℤ}
    (hl : l = 0 ∨ ∀ y ∈ K, ∃ b, φ y = framePole b) :
    partSection φ K ∈ lineSections (Empty.elim : Empty → Y × Y) φ l := by
  classical
  refine ⟨fun b y => ⟨fun h => ?_, fun h => if_neg fun h' => h'.2 h⟩, fun y c hc h => ?_,
    fun _ k => k.elim⟩
  · by_cases hy : y ∈ K
    · refine (mdifferentiableAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_singleton.preimage hφ).isOpen_compl.mem_nhds (x := y) h,
        hK.isOpen.mem_nhds hy] with x hx hxK
      exact if_pos ⟨hxK, hx⟩
    · refine (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with x hx
      exact if_neg fun h' => hx h'.1
  · have h1 : ∀ b', (c : OnePoint ℂ) ≠ framePole b' := fun b' => by
      cases b' <;> simp [framePole, hc]
    by_cases hy : y ∈ K
    · obtain rfl | hl := hl
      · simp [partSection, hy, h, h1]
      · obtain ⟨b, hb⟩ := hl y hy
        exact (h1 b (h ▸ hb)).elim
    · simp [partSection, hy]

omit [RiemannSurface Y] in
theorem HasLinePoles.congr {l : ℤ} {θ : Bool → atlas ℂ Y → ℂ → ℂ} {S : Set Y}
    {a a' : Bool → Y → ℂ} (h : HasLinePoles φ l θ S a)
    (ha : ∀ b, ∀ x ∈ S, φ x ≠ framePole b → a b x = a' b x) : HasLinePoles φ l θ S a' :=
  ⟨h.isForm, h.eq_zpow_mul, fun b x hx hb => ha b x hx hb ▸ h.hasSimpleResidue b x hx hb⟩

variable [CompactSpace Y]

/-- **Residues on one component**: numbers that are orthogonal to the values of the sections of
`O(l)` are the residues of a differential with values in `O(-l)`. -/
theorem exists_hasLinePoles_component (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (h : HasEnds φ)
    {S : Finset Y} (hS : ∀ x ∈ S, ∃ b, φ x = framePole b) {l : ℤ} {a : Y → ℂ}
    (ha : ∀ v ∈ lineSections (Empty.elim : Empty → Y × Y) φ l,
      ∑ x ∈ S, a x * v (frameAt φ x) x = 0) (K : ConnectedComponents Y) :
    ∃ θ, HasLinePoles φ (-l) θ S fun _ => (ConnectedComponents.mk ⁻¹' {K}).indicator a := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ Y
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
  set P : Set Y := ConnectedComponents.mk ⁻¹' {(y : ConnectedComponents Y)} with hPdef
  have hP : P = connectedComponent y := connectedComponents_preimage_singleton
  have hPc : IsClopen P := hP ▸ ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have h0 : ∀ {x b}, φ x = framePole b → φ x = ((0 : ℂ) : OnePoint ℂ) ∨ φ x = ∞ :=
    fun {x b} hb => by cases b <;> simp [hb, framePole]
  by_cases hl : l = 0 ∨ ∀ x ∈ P, ∃ b, φ x = framePole b
  · -- the differential is the product with a constant
    have h1 := ha _ (partSection_mem hφ.continuous hPc hl)
    obtain ⟨η, hη⟩ := exists_hasPoles (S := S) (a := P.indicator a) fun K => by
      by_cases hK : K = y
      · rw [← h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx := ne_framePole_frameAt φ x
        by_cases hxP : x ∈ P
        · rw [if_pos (hxP.trans hK.symm), indicator_of_mem hxP, partSection, if_pos ⟨hxP, hx⟩,
            mul_one]
        · rw [if_neg fun h' => hxP (h'.trans hK), partSection, if_neg fun h' => hxP h'.1, mul_zero]
      · refine Finset.sum_eq_zero fun x hx => indicator_of_notMem (fun h' => hK ?_) a
        exact (Finset.mem_filter.1 hx).2.symm.trans h'
    obtain ⟨θ, hθ, -⟩ := exists_hasLinePoles_mul hφ.continuous S.finite_toSet subset_rfl
      (fun x hx => h0 (hS x hx).choose_spec) (partSection_mem hφ.continuous hPc (l := -l)
        (hl.imp_left fun h' => by rw [h', neg_zero])) hη (fun _ x hx => (hx.2 hx.1).elim)
    refine ⟨θ, hθ.congr fun b x _ hb => ?_⟩
    by_cases hxP : x ∈ P
    · rw [partSection, if_pos ⟨hxP, hb⟩, one_mul]
    · rw [indicator_of_notMem hxP, mul_zero]
  push Not at hl
  obtain ⟨hl0, x₁, hx₁, hx₁φ⟩ := hl
  have hends : ∀ b, ∃! x, x ∈ connectedComponent y ∧ φ x = framePole b :=
    (h y).resolve_left fun ⟨b, hb⟩ => hx₁φ b (hb x₁ (hP ▸ hx₁))
  choose e he heu using hends
  simp only [← hP] at he heu
  have hSP : ∀ x ∈ S, x ∈ P → ∃ c, x = e c := fun x hx hxP =>
    (hS x hx).imp fun c hc => heu c x ⟨hxP, hc⟩
  have hframe : ∀ c, frameAt φ (e c) = !c := fun c => by
    cases c <;> simp [frameAt, (he _).2, framePole]
  have hne : ∀ c, e c ≠ e (!c) := fun c h' => by
    have h1 := (he c).2
    rw [h', (he (!c)).2] at h1
    cases c <;> simp [framePole] at h1
  have hb' : ∀ {b' c : Bool} {x}, φ x = framePole c → φ x ≠ framePole b' → b' = !c :=
    fun {b' c x} h1 h2 => by
      cases b' <;> cases c <;> simp_all
  obtain hl | hl := lt_or_gt_of_ne hl0
  · -- `O(-l)` has sections that vanish over one end only
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -l = n := ⟨(-l).toNat, by omega⟩
    have hn0 : n ≠ 0 := by omega
    set S' : Finset Y := S ∪ {e false, e true}
    have heS' : ∀ c, e c ∈ S' := fun c => by cases c <;> simp [S']
    set α : Bool → ℂ := fun c => if e c ∈ S then a (e c) else 0 with hα
    have hη : ∀ b, ∃ η, HasPoles η (S' : Set Y)
        (Pi.single (e (!b)) (α (!b)) - Pi.single (e b) (α (!b))) := fun b =>
      exists_hasPoles fun K => by
        have h1 : ∀ c, ConnectedComponents.mk (e c) = (y : ConnectedComponents Y) := fun c =>
          (he c).1
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
          Finset.mem_filter, heS', h1, true_and, sub_self]
    choose η hη using hη
    have hθ : ∀ b, ∃ θ, HasLinePoles φ (-l) θ S fun b' x => endSection φ P n b b' x *
        (Pi.single (e (!b)) (α (!b)) - Pi.single (e b) (α (!b)) : Y → ℂ) x := fun b => by
      rw [hn]
      refine (exists_hasLinePoles_mul hφ.continuous S'.finite_toSet
        (Finset.coe_subset.2 Finset.subset_union_left) (fun x hx => ?_)
        (endSection_mem hφ hPc n b) (hη b) fun b' x hx hxb => ?_).imp fun _ hθ => hθ.1
      · obtain hx | hx := Finset.mem_union.1 hx
        · exact h0 (hS x hx).choose_spec
        · obtain rfl | hx := Finset.mem_insert.1 hx
          · exact h0 (he _).2
          · exact h0 (Finset.mem_singleton.1 hx ▸ (he _).2)
      · obtain ⟨c, rfl⟩ : ∃ c, x = e c := by
          obtain hx' | hx' := Finset.mem_union.1 hx.1
          · exact (hx.2 hx').elim
          · obtain rfl | hx' := Finset.mem_insert.1 hx'
            · exact ⟨_, rfl⟩
            · exact ⟨_, Finset.mem_singleton.1 hx'⟩
        rw [hb' (he c).2 hxb, endSection_not hn0 (he c).1 (he c).2]
        split_ifs with h1
        · subst h1
          rw [Bool.not_not, show α c = 0 from if_neg (by simpa using hx.2)]
          simp
        · rw [zero_mul]
    choose θ hθ using hθ
    refine ⟨_, (HasLinePoles.sum (s := Finset.univ) fun b _ => hθ b).congr fun b' x hx hxb => ?_⟩
    simp only [Finset.sum_apply]
    by_cases hxP : x ∈ P
    · obtain ⟨c, rfl⟩ := hSP x hx hxP
      rw [indicator_of_mem hxP, hb' (he c).2 hxb]
      simp only [endSection_not hn0 (he c).1 (he c).2, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Bool.not_not, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (hne c), sub_zero, hα, if_pos (show e c ∈ S from hx)]
    · rw [indicator_of_notMem hxP]
      exact Finset.sum_eq_zero fun b _ => by rw [endSection, if_neg fun h' => hxP h'.1, zero_mul]
  · -- the sections of `O(l)` show that the numbers are zero
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = n := ⟨l.toNat, by omega⟩
    have hn0 : n ≠ 0 := by omega
    refine ⟨_, (HasLinePoles.sum (s := (∅ : Finset Bool)) (θ := fun _ => 0) (a := fun _ => 0)
      fun b hb => (Finset.notMem_empty b hb).elim).congr fun b' x hx hxb => ?_⟩
    by_cases hxP : x ∈ P
    · obtain ⟨c, rfl⟩ := hSP x hx hxP
      have h1 := ha _ (endSection_mem hφ hPc n (!c))
      rw [Finset.sum_eq_single_of_mem (e c) hx fun x hx hxc => ?_, hframe,
        endSection_not hn0 (he c).1 (he c).2, if_pos rfl, mul_one] at h1
      · rw [indicator_of_mem hxP, h1]
        simp
      · by_cases hxP : x ∈ P
        · obtain ⟨c', rfl⟩ := hSP x hx hxP
          rw [hframe, endSection_not hn0 (he c').1 (he c').2, if_neg fun h' => hxc ?_, mul_zero]
          rw [Bool.not_inj h']
        · rw [endSection, if_neg fun h' => hxP h'.1, mul_zero]
    · rw [indicator_of_notMem hxP]
      simp

/-- **Differentials with given residues.**  Numbers at the nodes that are orthogonal to the
differences of the sections of the pull back of `O(l)` are the residues of a regular differential
with values in the pull back of `O(-l)`. -/
theorem exists_lineResidues_eq [Fintype κ] (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (h : HasEnds φ)
    (hnode : ∀ k, φ (node k).1 = φ (node k).2) (h0 : ∀ k, ∃ b, φ (node k).1 = framePole b)
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    {l : ℤ} {r : κ → ℂ}
    (hr : ∀ v, ∑ k, r k * lineDifferences node φ l (Empty.elim : Empty → Y × Y) v k = 0) :
    ∃ θ, lineResidues node φ (-l) θ = r := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ Y
  have : Finite (ConnectedComponents Y) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents Y)
  set B : κ × Bool → Y := fun p => if p.2 then (node p.1).2 else (node p.1).1
  set a : Y → ℂ := Function.extend B (fun p => if p.2 then -r p.1 else r p.1) 0
  have hS : ((Finset.univ.image B : Finset Y) : Set Y) = branches node := by
    ext x
    simp [B, branches, Prod.exists, Bool.exists_bool, ← exists_or]
  have haB : ∀ p, a (B p) = if p.2 then -r p.1 else r p.1 := fun p => hinj.extend_apply _ _ _
  have ha1 : ∀ k, a (node k).1 = r k := fun k => haB (k, false)
  have ha2 : ∀ k, a (node k).2 = -r k := fun k => haB (k, true)
  have hb : ∀ p : κ × Bool, φ (B p) = φ (node p.1).1 := by
    rintro ⟨k, _ | _⟩
    exacts [rfl, (hnode k).symm]
  have hθ := exists_hasLinePoles_component hφ h (S := Finset.univ.image B) (l := l) (a := a)
    (fun x hx => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact hb p ▸ h0 p.1) fun v hv => by
    rw [← hr ⟨v, hv⟩, Finset.sum_image fun p _ q _ h' => hinj h', Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, lineDifferences,
      LinearMap.coe_mk, AddHom.coe_mk, B]
    rw [ha1, ha2, frameAt_congr (hnode k)]
    ring
  choose θ hθ using hθ
  have hsum := (HasLinePoles.sum (s := Finset.univ) fun K _ => hθ K).congr
    (a' := fun _ => a) fun b x _ _ => by
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single (ConnectedComponents.mk x)]
      · exact indicator_of_mem (show x ∈ ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x}
          from rfl) a
      · exact fun K _ hK => indicator_of_notMem (fun h' => hK h'.symm) a
      · exact fun h' => (h' (Finset.mem_univ _)).elim
  rw [hS] at hsum
  have hres : ∀ b k, φ (node k).1 ≠ framePole b →
      HasSimpleResidue ((∑ K, θ K) b) (node k).1 (r k) ∧
        HasSimpleResidue ((∑ K, θ K) b) (node k).2 (-r k) := fun b k hk =>
    ⟨ha1 k ▸ hsum.hasSimpleResidue b (node k).1 (.inl ⟨k, rfl⟩) hk,
      ha2 k ▸ hsum.hasSimpleResidue b (node k).2 (.inr ⟨k, rfl⟩) (hnode k ▸ hk)⟩
  refine ⟨⟨∑ K, θ K, hsum.isForm, hsum.eq_zpow_mul, fun b k hk => ⟨r k, hres b k hk⟩⟩,
    funext fun k => ?_⟩
  exact (hasSimpleResidue_lineResidues _ k).1.unique (hres _ k (ne_framePole_frameAt φ _)).1

end GromovWitten.FixedMaps
