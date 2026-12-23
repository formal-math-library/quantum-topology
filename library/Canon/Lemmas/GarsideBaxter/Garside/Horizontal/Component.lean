import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Frame

/-!
# The components of horizontal elements

Let `Σ` be a horizontal system of an affine Coxeter element `c`. The roots of the subspace of a
horizontal element are sums of arcs of `Σ` vanishing at a common coordinate of a rotation, so
each lies in the span of one orbit of `c`. The component of the element at an orbit is the
horizontal element whose subspace is the part in the span of the orbit. Elements are the products
of their components, and any choice of components occurs.

* `GarsideBaxter.HorizontalSystem.Orbit`: the orbits.
* `GarsideBaxter.HorizontalSystem.span_inf_orbitSpan`: proper sets split along orbits.
* `GarsideBaxter.HorizontalSystem.comp`: the component at an orbit.
* `GarsideBaxter.HorizontalSystem.comp_mul`, `GarsideBaxter.HorizontalSystem.eq_of_comp_eq`,
  `GarsideBaxter.HorizontalSystem.exists_of_comp`: the product decomposition.
-/

namespace GarsideBaxter

open Module Submodule

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}

namespace HorizontalSystem

variable (H : HorizontalSystem M l)

open Classical in
/-- The orbit of a simple. -/
noncomputable def orbit (g : B → ℝ) : Finset (B → ℝ) :=
  H.simples.filter fun f => ∃ k : ℕ, H.shift^[k] g = f

/-- The orbits of the simples. -/
abbrev Orbit := {O // O ∈ H.simples.image H.orbit}

/-- The span of an orbit. -/
noncomputable abbrev orbitSpan (O : H.Orbit) : Submodule ℝ (B → ℝ) :=
  span ℝ (O.1 : Set (B → ℝ))

/-- The orbit of a simple as an orbit. -/
noncomputable def orbitOf {g : B → ℝ} (hg : g ∈ H.simples) : H.Orbit :=
  ⟨H.orbit g, Finset.mem_image_of_mem _ hg⟩

variable {H}

/-- The simples of an orbit. -/
theorem mem_orbit {f g : B → ℝ} :
    f ∈ H.orbit g ↔ f ∈ H.simples ∧ ∃ k : ℕ, H.shift^[k] g = f := by
  simp [orbit]

/-- An orbit consists of simples. -/
theorem Orbit.subset (O : H.Orbit) : O.1 ⊆ H.simples := by
  obtain ⟨g, -, hgO⟩ := Finset.mem_image.1 O.2
  exact fun x hx => (mem_orbit.1 (hgO ▸ hx)).1

/-- Every simple has a positive period. -/
theorem exists_iterate_eq_self {g : B → ℝ} (hg : g ∈ H.simples) :
    ∃ p : ℕ, 0 < p ∧ H.shift^[p] g = g := by
  let F : H.simples → H.simples := fun x => ⟨H.shift x, H.map_mem _ x.2⟩
  obtain ⟨p, hp, h⟩ := Function.Injective.mem_periodicPts (f := F)
    (fun x y e => Subtype.ext (H.shift_injective (congrArg Subtype.val e))) ⟨g, hg⟩
  refine ⟨p, hp, ?_⟩
  have hs : Function.Semiconj Subtype.val F H.shift := fun _ => rfl
  exact (((hs.iterate_right p).eq ⟨g, hg⟩).symm.trans (congrArg Subtype.val h))

/-- An orbit is the orbit of each of its members. -/
theorem Orbit.eq_orbit (O : H.Orbit) {f : B → ℝ} (hf : f ∈ O.1) : H.orbit f = O.1 := by
  obtain ⟨g, hg, hgO⟩ := Finset.mem_image.1 O.2
  rw [← hgO] at hf ⊢
  obtain ⟨-, k, rfl⟩ := mem_orbit.1 hf
  obtain ⟨p, hp, hper⟩ := exists_iterate_eq_self hg
  have hback : H.shift^[p * k - k] (H.shift^[k] g) = g := by
    rw [← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hp)]
    exact (Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt H.shift p g from hper) k).eq
  ext x
  simp only [mem_orbit, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j + k, Function.iterate_add_apply ..⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j + (p * k - k), by rw [Function.iterate_add_apply, hback]⟩

/-- A simple lies in its orbit. -/
theorem self_mem_orbitOf {g : B → ℝ} (hg : g ∈ H.simples) : g ∈ (H.orbitOf hg).1 :=
  mem_orbit.2 ⟨hg, 0, rfl⟩

/-- Different orbits are disjoint. -/
theorem Orbit.eq_of_mem {O O' : H.Orbit} {g : B → ℝ} (h : g ∈ O.1) (h' : g ∈ O'.1) : O = O' :=
  Subtype.ext ((O.eq_orbit h).symm.trans (O'.eq_orbit h'))

/-- An orbit is stable under the shift in both directions. -/
theorem Orbit.shift_mem_iff (O : H.Orbit) {g : B → ℝ} (hg : g ∈ H.simples) :
    H.shift g ∈ O.1 ↔ g ∈ O.1 := by
  have h1 : H.shift g ∈ (H.orbitOf hg).1 := mem_orbit.2 ⟨H.map_mem _ hg, 1, rfl⟩
  exact ⟨fun h => (Orbit.eq_of_mem h h1) ▸ self_mem_orbitOf hg,
    fun h => (Orbit.eq_of_mem h (self_mem_orbitOf hg)) ▸ h1⟩

/-- The shift maps the span of an orbit onto itself. -/
theorem map_orbitSpan (O : H.Orbit) : (H.orbitSpan O).map H.shift = H.orbitSpan O := by
  have h : O.1.image H.shift = O.1 :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun x hx => (O.shift_mem_iff (O.subset hx)).2 hx)
      (Finset.card_image_of_injective _ H.shift_injective).ge
  rw [map_span, ← Finset.coe_image, h]

/-- The inverse of the Coxeter element maps the span of an orbit onto itself. -/
theorem map_inv_orbitSpan (O : H.Orbit) :
    (H.orbitSpan O).map (M.titsRepresentation (M.toCoxeterSystem.wordProd l)⁻¹) =
      H.orbitSpan O := by
  conv_lhs => rw [← map_orbitSpan O, ← Submodule.map_comp]
  rw [show M.titsRepresentation (M.toCoxeterSystem.wordProd l)⁻¹ ∘ₗ H.shift = LinearMap.id from
    LinearMap.ext fun x => M.titsRepresentation.inv_self_apply _ x, Submodule.map_id]

/-- The Euler form vanishes between different orbits. -/
theorem eulerForm_eq_zero_of_ne {O O' : H.Orbit} (h : O ≠ O') {x y : B → ℝ}
    (hx : x ∈ H.orbitSpan O) (hy : y ∈ H.orbitSpan O') : eulerForm M l x y = 0 :=
  Triangular.apply_eq_zero_of_forall_mem (φ := eulerForm M l x) (fun g hg =>
    Triangular.apply_eq_zero_of_forall_mem (φ := (eulerForm M l).flip g) (fun f hf => by
      rw [LinearMap.BilinForm.flip_apply, H.eulerForm_eq f (O.subset hf) g (O'.subset hg),
        if_neg, if_neg, sub_zero]
      · rintro rfl
        exact h (Orbit.eq_of_mem ((O.shift_mem_iff (O.subset hf)).2 hf) hg)
      · rintro rfl
        exact h (Orbit.eq_of_mem hf hg)) hx) hy

/-- The span of a proper set meets that of an orbit in the span of their intersection. -/
theorem span_inf_orbitSpan {T : Finset (B → ℝ)} (hT : H.Proper T) (O : H.Orbit) :
    span ℝ (T : Set (B → ℝ)) ⊓ H.orbitSpan O = span ℝ ((T ∩ O.1 : Finset (B → ℝ)) : Set _) := by
  refine le_antisymm ?_ (le_inf (span_mono (Finset.coe_subset.2 Finset.inter_subset_left))
    (span_mono (Finset.coe_subset.2 Finset.inter_subset_right)))
  rintro x ⟨hxT, hxO⟩
  obtain ⟨b, -, hb⟩ := mem_span_finset.1 hxT
  obtain ⟨a, -, ha⟩ := mem_span_finset.1 hxO
  have hoff : ∀ f ∈ H.simples, f ∉ O.1 →
      (if f ∈ T then b f else 0) = if H.shift f ∈ T then b (H.shift f) else 0 := fun f hf hfO => by
    have h1 := H.eulerForm_sum_right hT.1 b hf
    have h2 := H.eulerForm_sum_right O.subset a hf
    rw [hb] at h1
    rw [ha, if_neg hfO, if_neg (mt (O.shift_mem_iff hf).1 hfO), sub_zero] at h2
    linarith
  have hzero : ∀ g ∈ T, g ∉ O.1 → b g = 0 := fun g hg hgO => by
    obtain ⟨k, hk⟩ := hT.2 g hg
    have iter : ∀ j : ℕ, H.shift^[j] g ∉ O.1 ∧ (if g ∈ T then b g else 0) =
        if H.shift^[j] g ∈ T then b (H.shift^[j] g) else 0 := by
      intro j
      induction j with
      | zero => exact ⟨hgO, rfl⟩
      | succ j ih =>
        have hj := H.iterate_mem (hT.1 hg) j
        rw [Function.iterate_succ_apply']
        exact ⟨mt (O.shift_mem_iff hj).1 ih.1, ih.2.trans (hoff _ hj ih.1)⟩
    simpa [hg, hk] using (iter k).2
  rw [← hb, ← Finset.sum_filter_add_sum_filter_not T (fun g => g ∈ O.1),
    Finset.sum_eq_zero (s := T.filter fun g => ¬g ∈ O.1) fun g hg => by
      obtain ⟨hg, hgO⟩ := Finset.mem_filter.1 hg
      rw [hzero g hg hgO, zero_smul], add_zero, Finset.filter_mem_eq_inter]
  exact sum_mem fun g hg => smul_mem _ _ (subset_span hg)

variable (hmem : ∀ b, b ∈ l) (hl : l.Nodup) (hM : M.IsIrreducibleAffine)

include hmem hl hM in
/-- A horizontal root vanishing at a coordinate of a rotation lies in the span of one orbit and
in that of the simples vanishing there. -/
theorem exists_orbit_of_root {n : ℤ} {s : B} {a : B → ℝ} (ha : IsRoot M a)
    (hd : eulerForm M l (nullVector M) a = 0) (hz : coordAt M l n s a = 0) :
    ∃ O : H.Orbit, a ∈ span ℝ (H.zeroSet n s : Set (B → ℝ)) ∧ a ∈ H.orbitSpan O := by
  suffices key : ∀ a, IsRoot M a → 0 ≤ a → eulerForm M l (nullVector M) a = 0 →
      coordAt M l n s a = 0 →
      ∃ O : H.Orbit, a ∈ span ℝ (H.zeroSet n s : Set (B → ℝ)) ∧ a ∈ H.orbitSpan O by
    rcases ha.nonneg_or_nonpos with hp | hn
    · exact key a ha hp hd hz
    · obtain ⟨O, h1, h2⟩ := key (-a) ha.neg (neg_nonneg.2 hn) (by simp [hd]) (by simp [hz])
      exact ⟨O, neg_mem_iff.1 h1, neg_mem_iff.1 h2⟩
  intro a ha hp hd hz
  obtain ⟨e, k, hsub, rfl⟩ := H.exists_arc hmem hM hl ha hp hd hz
  have he : e ∈ H.simples := (Finset.mem_filter.1 (hsub (H.self_mem_arc e k))).1
  refine ⟨H.orbitOf he, sum_mem fun x hx => subset_span (hsub hx),
    sum_mem fun x hx => subset_span ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact mem_orbit.2 ⟨H.iterate_mem he i, i, rfl⟩

variable {n : ℤ} {s : B} {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a)
  (hd : ∀ a ∈ as, eulerForm M l (nullVector M) a = 0) (hz : ∀ a ∈ as, coordAt M l n s a = 0)

include hmem hl hM has hd hz in
/-- The span of a list of horizontal roots with a common vanishing coordinate meets that of an
orbit in the span of the members in it. -/
theorem span_list_inf_orbitSpan (O : H.Orbit) :
    span ℝ {x | x ∈ as} ⊓ H.orbitSpan O = span ℝ {x | x ∈ as ∧ x ∈ H.orbitSpan O} := by
  refine le_antisymm (fun x ⟨hx, hxO⟩ => ?_)
    (le_inf (span_mono fun x hx => hx.1) (span_le.2 fun x hx => hx.2))
  have hT := H.proper_zeroSet hmem hM hl n s
  set T := H.zeroSet n s
  set R := {x | x ∈ as ∧ x ∉ H.orbitSpan O} with hR
  have hsplit : {x | x ∈ as} = {x | x ∈ as ∧ x ∈ H.orbitSpan O} ∪ R := by
    ext y
    simp only [hR, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  rw [hsplit, span_union] at hx
  obtain ⟨y, hy, z, hz', rfl⟩ := mem_sup.1 hx
  have hzO : z ∈ H.orbitSpan O :=
    (Submodule.add_mem_iff_right _ (span_le.2 (fun w hw => hw.2) hy : y ∈ H.orbitSpan O)).1 hxO
  have hzT : z ∈ span ℝ ((T \ O.1 : Finset (B → ℝ)) : Set (B → ℝ)) := by
    refine span_le.2 (fun w hw => ?_) hz'
    obtain ⟨O', h1, h2⟩ := exists_orbit_of_root hmem hl hM (has w hw.1) (hd w hw.1) (hz w hw.1)
    have hne : O' ≠ O := fun e => hw.2 (e ▸ h2)
    have h3 : w ∈ span ℝ ((T ∩ O'.1 : Finset (B → ℝ)) : Set (B → ℝ)) := by
      rw [← span_inf_orbitSpan hT O']
      exact ⟨h1, h2⟩
    refine span_mono (Finset.coe_subset.2 fun v hv => ?_) h3
    obtain ⟨hvT, hv⟩ := Finset.mem_inter.1 hv
    exact Finset.mem_sdiff.2 ⟨hvT, fun hv' => hne (Orbit.eq_of_mem hv hv')⟩
  have h0 : z ∈ span ℝ (((T \ O.1) ∩ O.1 : Finset (B → ℝ)) : Set (B → ℝ)) := by
    rw [← span_inf_orbitSpan (hT.mono H Finset.sdiff_subset) O]
    exact ⟨hzT, hzO⟩
  rw [Finset.sdiff_inter_self, Finset.coe_empty, span_empty, mem_bot] at h0
  rwa [h0, add_zero]

open Classical in
/-- The component of an element at an orbit: the horizontal element with the part of its
subspace in the span of the orbit, and the identity when there is none. -/
noncomputable def comp (O : H.Orbit) (u : M.Group) : M.Group :=
  if h : ∃ z, IsHorizontalElement M l z ∧
    intervalSpace M z = intervalSpace M u ⊓ H.orbitSpan O then h.choose else 1

/-- A horizontal element with the subspace of a component is the component. -/
theorem comp_eq (hker : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1) (hl : l.Nodup)
    (hmem : ∀ b, b ∈ l) {O : H.Orbit} {u z : M.Group}
    (hz : IsHorizontalElement M l z)
    (hspace : intervalSpace M z = intervalSpace M u ⊓ H.orbitSpan O) : comp O u = z := by
  have h : ∃ z, IsHorizontalElement M l z ∧
      intervalSpace M z = intervalSpace M u ⊓ H.orbitSpan O := ⟨z, hz, hspace⟩
  rw [comp, dif_pos h]
  exact eq_of_intervalSpace_eq hl hmem hker h.choose_spec.1.1 hz.1
    (h.choose_spec.2.trans hspace.symm)

include hmem hl hM has hd hz in
open Classical in
/-- The component of the product of a triangular list of horizontal roots with a common
vanishing coordinate is the product of the members in the orbit. -/
theorem comp_rootProd (htri : as.Pairwise fun a b => eulerForm M l b a = 0) (O : H.Orbit) :
    comp O (rootProd M as) = rootProd M (as.filter fun x => decide (x ∈ H.orbitSpan O)) ∧
      reflectionLength M.toCoxeterSystem (comp O (rootProd M as)) =
        (as.filter fun x => decide (x ∈ H.orbitSpan O)).length ∧
      IsHorizontalElement M l (comp O (rootProd M as)) ∧
      intervalSpace M (comp O (rootProd M as)) =
        intervalSpace M (rootProd M as) ⊓ H.orbitSpan O := by
  set fs := as.filter fun x => decide (x ∈ H.orbitSpan O) with hfs
  have hsub : ∀ x ∈ fs, x ∈ as := fun x hx => (List.mem_filter.1 hx).1
  obtain ⟨-, -, hu⟩ := isHorizontalElement_rootProd hl hmem hM has hd hz htri
  obtain ⟨hz1, hz2, hz3⟩ := isHorizontalElement_rootProd hl hmem hM (n := n) (s := s) (as := fs)
    (fun x hx => has x (hsub x hx)) (fun x hx => hd x (hsub x hx))
    (fun x hx => hz x (hsub x hx)) (htri.filter _)
  have hspace : intervalSpace M (rootProd M fs) =
      intervalSpace M (rootProd M as) ⊓ H.orbitSpan O := by
    rw [hz3, hu, span_list_inf_orbitSpan hmem hl hM has hd hz O]
    simp [hfs, List.mem_filter]
  rw [comp_eq (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) hl hmem hz1 hspace]
  exact ⟨rfl, hz2, hz1, hspace⟩

omit has hd hz in
include hmem hl hM in
/-- A horizontal element has a triangular shortest word of horizontal roots with a common
vanishing coordinate. -/
theorem exists_horizontal_word {u : M.Group} (hu : IsHorizontalElement M l u) :
    ∃ (as : List (B → ℝ)) (n : ℤ) (s : B), (∀ a ∈ as, IsRoot M a) ∧
      (∀ a ∈ as, eulerForm M l (nullVector M) a = 0) ∧ (∀ a ∈ as, coordAt M l n s a = 0) ∧
      (as.Pairwise fun a b => eulerForm M l b a = 0) ∧ rootProd M as = u ∧
      as.length = reflectionLength M.toCoxeterSystem u ∧
      intervalSpace M u = span ℝ {x | x ∈ as} := by
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  obtain ⟨n, s, hns⟩ := hu.exists_coordAt_eq_zero hl hmem hM
  obtain ⟨as, has, hla, hp⟩ := exists_minimal_rootList u
  have has' : ∀ a ∈ as, IsRoot M a := fun a ha => (has a ha).1
  have hs := intervalSpace_eq_span hl hmem hker hu.1 has' hp hla
  exact ⟨as, n, s, has', fun a ha => hu.2 (hs ▸ subset_span ha),
    fun a ha => hns a (hs ▸ subset_span ha), pairwise_of_mem hl hmem hker hu.1 has' hp hla, hp,
    hla, hs⟩

omit has hd hz in
include hmem hl hM in
/-- The defining property of a component. -/
theorem comp_spec {u : M.Group} (hu : IsHorizontalElement M l u) (O : H.Orbit) :
    IsHorizontalElement M l (comp O u) ∧
      intervalSpace M (comp O u) = intervalSpace M u ⊓ H.orbitSpan O := by
  obtain ⟨as, n, s, has, hd, hz, htri, rfl, -, -⟩ := exists_horizontal_word hmem hl hM hu
  exact (comp_rootProd hmem hl hM has hd hz htri O).2.2

omit has hd hz in
include hmem hl hM in
/-- The components are idempotent. -/
theorem comp_comp {u : M.Group} (hu : IsHorizontalElement M l u) (O : H.Orbit) :
    comp O (comp O u) = comp O u := by
  obtain ⟨h1, h2⟩ := comp_spec hmem hl hM hu O
  exact comp_eq (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) hl hmem h1
    (by rw [h2, inf_assoc, inf_idem])

omit has hd hz in
include hmem hl hM in
/-- A component has trivial components at the other orbits. -/
theorem comp_comp_of_ne {u : M.Group} (hu : IsHorizontalElement M l u) {O O' : H.Orbit}
    (h : O ≠ O') : comp O' (comp O u) = 1 := by
  refine comp_eq (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) hl hmem
    isHorizontalElement_one ?_
  obtain ⟨as, n, s, has, hd, hz, -, -, -, hs⟩ := exists_horizontal_word hmem hl hM hu
  rw [(comp_spec hmem hl hM hu O).2, hs,
    span_list_inf_orbitSpan hmem hl hM has hd hz O]
  refine le_antisymm (le_trans (span_le.2 fun x hx => absurd hx.2 (by simp)) bot_le) ?_
  intro x hx
  obtain ⟨hxO, hxO'⟩ := hx
  have hT := H.proper_zeroSet hmem hM hl n s
  have h1 : x ∈ span ℝ ((H.zeroSet n s ∩ O.1 : Finset (B → ℝ)) : Set (B → ℝ)) := by
    rw [← span_inf_orbitSpan hT O]
    refine ⟨span_le.2 (fun a ha => ?_) hxO, span_le.2 (fun a ha => ha.2) hxO⟩
    obtain ⟨-, h, -⟩ :=
      exists_orbit_of_root (H := H) hmem hl hM (has a ha.1) (hd a ha.1) (hz a ha.1)
    exact h
  have h2 : x ∈ span ℝ (((H.zeroSet n s ∩ O.1) ∩ O'.1 : Finset (B → ℝ)) : Set (B → ℝ)) := by
    rw [← span_inf_orbitSpan (hT.mono H Finset.inter_subset_left) O']
    exact ⟨h1, hxO'⟩
  rw [show (H.zeroSet n s ∩ O.1) ∩ O'.1 = ∅ from Finset.eq_empty_of_forall_notMem fun v hv => by
    simp only [Finset.mem_inter] at hv
    exact h (Orbit.eq_of_mem hv.1.2 hv.2), Finset.coe_empty, span_empty, mem_bot] at h2
  simp [h2]

omit has hd hz in
include hmem hl hM in
/-- The components of a horizontal element determine it. -/
theorem eq_of_comp_eq {u v : M.Group} (hu : IsHorizontalElement M l u)
    (hv : IsHorizontalElement M l v) (h : ∀ O : H.Orbit, comp O u = comp O v) : u = v := by
  have key : ∀ {u v}, IsHorizontalElement M l u → IsHorizontalElement M l v →
      (∀ O : H.Orbit, comp O u = comp O v) → intervalSpace M u ≤ intervalSpace M v := by
    intro u v hu hv h
    obtain ⟨as, n, s, has, hd, hz, -, -, -, hs⟩ := exists_horizontal_word hmem hl hM hu
    rw [hs]
    refine span_le.2 fun a ha => ?_
    obtain ⟨O, -, hO⟩ := exists_orbit_of_root (H := H) hmem hl hM (has a ha) (hd a ha) (hz a ha)
    have : a ∈ intervalSpace M u ⊓ H.orbitSpan O := ⟨hs ▸ subset_span ha, hO⟩
    rw [← (comp_spec hmem hl hM hu O).2, h O, (comp_spec hmem hl hM hv O).2] at this
    exact this.1
  exact eq_of_intervalSpace_eq hl hmem (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM)
    hu.1 hv.1 (le_antisymm (key hu hv h) (key hv hu fun O => (h O).symm))

omit has hd hz in
include hmem hl hM in
/-- The components of an additive product are the products of the components. -/
theorem comp_mul {a b : M.Group} (hab : IsHorizontalElement M l (a * b))
    (hlen : reflectionLength M.toCoxeterSystem a + reflectionLength M.toCoxeterSystem b =
      reflectionLength M.toCoxeterSystem (a * b)) (O : H.Orbit) :
    comp O a * comp O b = comp O (a * b) ∧
      reflectionLength M.toCoxeterSystem (comp O a) +
          reflectionLength M.toCoxeterSystem (comp O b) =
        reflectionLength M.toCoxeterSystem (comp O (a * b)) := by
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  obtain ⟨ha, hb⟩ := (isHorizontalElement_mul_iff hl hmem hker hab.1 hlen).1 hab
  obtain ⟨n, s, hns⟩ := hab.exists_coordAt_eq_zero hl hmem hM
  obtain ⟨as, has, hla, hp⟩ := exists_minimal_rootList a
  obtain ⟨bs, hbs, hlb, hq⟩ := exists_minimal_rootList b
  have hroot : ∀ x ∈ as ++ bs, IsRoot M x := fun x hx =>
    (List.mem_append.1 hx).elim (fun hx => (has x hx).1) fun hx => (hbs x hx).1
  have hp' : rootProd M (as ++ bs) = a * b := by rw [rootProd_append, hp, hq]
  have hl' : (as ++ bs).length = reflectionLength M.toCoxeterSystem (a * b) := by
    rw [List.length_append, hla, hlb, hlen]
  have hs := intervalSpace_eq_span hl hmem hker hab.1 hroot hp' hl'
  have hd : ∀ x ∈ as ++ bs, eulerForm M l (nullVector M) x = 0 := fun x hx =>
    hab.2 (hs ▸ subset_span hx)
  have hz : ∀ x ∈ as ++ bs, coordAt M l n s x = 0 := fun x hx => hns x (hs ▸ subset_span hx)
  have htri := pairwise_of_mem hl hmem hker hab.1 hroot hp' hl'
  obtain ⟨h1, h2, -⟩ := comp_rootProd hmem hl hM hroot hd hz htri O
  obtain ⟨htri1, htri2, -⟩ := List.pairwise_append.1 htri
  obtain ⟨h3, h4, -⟩ := comp_rootProd hmem hl hM (as := as) (fun x hx => (has x hx).1)
    (fun x hx => hd x (List.mem_append_left _ hx)) (fun x hx => hz x (List.mem_append_left _ hx))
    htri1 O
  obtain ⟨h5, h6, -⟩ := comp_rootProd hmem hl hM (as := bs) (fun x hx => (hbs x hx).1)
    (fun x hx => hd x (List.mem_append_right _ hx))
    (fun x hx => hz x (List.mem_append_right _ hx)) htri2 O
  rw [hp] at h3 h4
  rw [hq] at h5 h6
  rw [hp', List.filter_append] at h1 h2
  exact ⟨by rw [h3, h5, h1, rootProd_append], by rw [h2, h4, h6, List.length_append]⟩

omit has hd hz in
include hmem hl hM in
/-- Any elements of the components are those of a horizontal element. -/
theorem exists_of_comp (f : H.Orbit → M.Group)
    (hf : ∀ O, IsHorizontalElement M l (f O) ∧ comp O (f O) = f O) :
    ∃ u, IsHorizontalElement M l u ∧ ∀ O, comp O u = f O := by
  classical
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  have hword := fun O => exists_horizontal_word hmem hl hM (hf O).1
  choose w n₀ s₀ hroot hd₀ hz₀ htri hp hlen hs using hword
  have hwO : ∀ O, ∀ x ∈ w O, x ∈ H.orbitSpan O := fun O x hx => by
    have : x ∈ intervalSpace M (comp O (f O)) := by
      rw [(hf O).2, hs]
      exact subset_span hx
    rw [(comp_spec hmem hl hM (hf O).1 O).2] at this
    exact this.2
  have hwT : ∀ O, ∀ x ∈ w O,
      x ∈ span ℝ ((H.zeroSet (n₀ O) (s₀ O) ∩ O.1 : Finset (B → ℝ)) : Set (B → ℝ)) :=
    fun O x hx => by
      rw [← span_inf_orbitSpan (H.proper_zeroSet hmem hM hl _ _) O]
      obtain ⟨-, h, -⟩ :=
        exists_orbit_of_root (H := H) hmem hl hM (hroot O x hx) (hd₀ O x hx) (hz₀ O x hx)
      exact ⟨h, hwO O x hx⟩
  obtain ⟨n, s, hns⟩ := H.exists_coordAt
    (Finset.univ.biUnion fun O : H.Orbit => H.zeroSet (n₀ O) (s₀ O) ∩ O.1)
    (Finset.biUnion_subset.2 fun O _ => Finset.inter_subset_right.trans O.subset) fun g hg => by
      obtain ⟨O, -, hgO⟩ := Finset.mem_biUnion.1 hg
      obtain ⟨hgz, hgO⟩ := Finset.mem_inter.1 hgO
      obtain ⟨k, hk⟩ := (H.proper_zeroSet hmem hM hl (n₀ O) (s₀ O)).2 g hgz
      refine ⟨k, fun hmemk => ?_⟩
      obtain ⟨O', -, hk'⟩ := Finset.mem_biUnion.1 hmemk
      obtain ⟨hk'z, hk'O⟩ := Finset.mem_inter.1 hk'
      have : H.shift^[k] g ∈ O.1 := by
        rw [← O.eq_orbit hgO]
        exact mem_orbit.2 ⟨H.iterate_mem (O.subset hgO) k, k, rfl⟩
      obtain rfl := Orbit.eq_of_mem hk'O this
      exact hk hk'z
  set L := (Finset.univ.toList : List H.Orbit).flatMap w with hL
  have hLmem : ∀ {x}, x ∈ L ↔ ∃ O, x ∈ w O := by simp [hL]
  have hLroot : ∀ x ∈ L, IsRoot M x := fun x hx => by
    obtain ⟨O, hO⟩ := hLmem.1 hx
    exact hroot O x hO
  have hLd : ∀ x ∈ L, eulerForm M l (nullVector M) x = 0 := fun x hx => by
    obtain ⟨O, hO⟩ := hLmem.1 hx
    exact hd₀ O x hO
  have hLz : ∀ x ∈ L, coordAt M l n s x = 0 := fun x hx => by
    obtain ⟨O, hO⟩ := hLmem.1 hx
    exact Triangular.apply_eq_zero_of_forall_mem (fun g hg => hns g
      (Finset.mem_biUnion.2 ⟨O, Finset.mem_univ _, hg⟩)) (hwT O x hO)
  have hLtri : L.Pairwise fun a b => eulerForm M l b a = 0 := by
    rw [hL, List.pairwise_flatMap]
    exact ⟨fun O _ => htri O, (Finset.nodup_toList _).imp fun hne x hx y hy =>
      eulerForm_eq_zero_of_ne (Ne.symm hne) (hwO _ y hy) (hwO _ x hx)⟩
  obtain ⟨hu, -, hus⟩ := isHorizontalElement_rootProd hl hmem hM hLroot hLd hLz hLtri
  refine ⟨_, hu, fun O => comp_eq hker hl hmem (hf O).1 ?_⟩
  rw [hus, span_list_inf_orbitSpan hmem hl hM hLroot hLd hLz O, hs]
  refine le_antisymm (span_mono fun x hx => ⟨hLmem.2 ⟨O, hx⟩, hwO O x hx⟩)
    (span_le.2 fun x hx => ?_)
  obtain ⟨O', hO'⟩ := hLmem.1 hx.1
  by_cases he : O' = O
  · exact subset_span (he ▸ hO')
  · exfalso
    have h := eulerForm_eq_zero_of_ne he (hwO O' x hO') hx.2
    rw [(hLroot x hx.1).eulerForm_self M hmem] at h
    exact one_ne_zero h

omit has hd hz in
include hmem hl hM in
/-- A product of horizontal elements whose components multiply additively is additive. -/
theorem mul_eq_of_comp {a b u : M.Group} (ha : IsHorizontalElement M l a)
    (hb : IsHorizontalElement M l b) (hu : IsHorizontalElement M l u)
    (h : ∀ O : H.Orbit, comp O a * comp O b = comp O u ∧
      reflectionLength M.toCoxeterSystem (comp O a) +
          reflectionLength M.toCoxeterSystem (comp O b) =
        reflectionLength M.toCoxeterSystem (comp O u)) :
    a * b = u ∧ reflectionLength M.toCoxeterSystem a + reflectionLength M.toCoxeterSystem b =
      reflectionLength M.toCoxeterSystem u := by
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  obtain ⟨n, s, hns⟩ := hu.exists_coordAt_eq_zero hl hmem hM
  obtain ⟨as, _, _, has, had, haz, hatri, hap, hal, has'⟩ := exists_horizontal_word hmem hl hM ha
  obtain ⟨bs, _, _, hbs, hbd, hbz, hbtri, hbp, hbl, hbs'⟩ := exists_horizontal_word hmem hl hM hb
  have hprod : ∀ O : H.Orbit, intervalSpace M (comp O a) ⊔ intervalSpace M (comp O b) =
      intervalSpace M (comp O u) := fun O => by
    rw [← (h O).1, intervalSpace_mul hl hmem hker ((h O).1.symm ▸ (comp_spec hmem hl hM hu O).1.1)
      (by rw [(h O).1]; exact (h O).2)]
  have hle : ∀ O : H.Orbit, intervalSpace M (comp O u) ≤ intervalSpace M u := fun O =>
    (comp_spec hmem hl hM hu O).2.le.trans inf_le_left
  have hin : ∀ x ∈ as, ∃ O : H.Orbit, x ∈ H.orbitSpan O ∧ x ∈ intervalSpace M (comp O a) :=
    fun x hx => by
      obtain ⟨O, -, hO⟩ := exists_orbit_of_root (H := H) hmem hl hM (has x hx) (had x hx) (haz x hx)
      exact ⟨O, hO, (comp_spec hmem hl hM ha O).2.ge ⟨has' ▸ subset_span hx, hO⟩⟩
  have hin' : ∀ x ∈ bs, ∃ O : H.Orbit, x ∈ H.orbitSpan O ∧ x ∈ intervalSpace M (comp O b) :=
    fun x hx => by
      obtain ⟨O, -, hO⟩ := exists_orbit_of_root (H := H) hmem hl hM (hbs x hx) (hbd x hx) (hbz x hx)
      exact ⟨O, hO, (comp_spec hmem hl hM hb O).2.ge ⟨hbs' ▸ subset_span hx, hO⟩⟩
  have hz : ∀ x ∈ as ++ bs, coordAt M l n s x = 0 := fun x hx => hns x <| by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨O, -, hO⟩ := hin x hx
      exact hle O ((hprod O).le (mem_sup_left hO))
    · obtain ⟨O, -, hO⟩ := hin' x hx
      exact hle O ((hprod O).le (mem_sup_right hO))
  have htri : (as ++ bs).Pairwise fun a b => eulerForm M l b a = 0 := by
    refine List.pairwise_append.2 ⟨hatri, hbtri, fun x hx y hy => ?_⟩
    obtain ⟨O, hxO, hx'⟩ := hin x hx
    obtain ⟨O', hyO, hy'⟩ := hin' y hy
    rcases eq_or_ne O O' with rfl | hne
    · exact eulerForm_eq_zero_of_mul hl hmem hker ((h O).1.symm ▸ (comp_spec hmem hl hM hu O).1.1)
        (by rw [(h O).1]; exact (h O).2) hx' hy'
    · exact eulerForm_eq_zero_of_ne hne.symm hyO hxO
  obtain ⟨h1, h2, -⟩ := isHorizontalElement_rootProd hl hmem hM
    (fun x hx => (List.mem_append.1 hx).elim (has x) (hbs x))
    (fun x hx => (List.mem_append.1 hx).elim (had x) (hbd x)) hz htri
  rw [rootProd_append, hap, hbp] at h1 h2
  rw [List.length_append, hal, hbl] at h2
  have he : a * b = u := eq_of_comp_eq hmem hl hM h1 hu fun O =>
    ((comp_mul hmem hl hM h1 h2.symm O).1).symm.trans (h O).1
  exact ⟨he, he ▸ h2.symm⟩

omit has hd hz in
include hmem hl hM in
/-- Conjugation by the Coxeter element commutes with the components. -/
theorem comp_conj {u : M.Group} (hu : IsHorizontalElement M l u) (O : H.Orbit) :
    comp O ((M.toCoxeterSystem.wordProd l)⁻¹ * u * M.toCoxeterSystem.wordProd l) =
      (M.toCoxeterSystem.wordProd l)⁻¹ * comp O u * M.toCoxeterSystem.wordProd l := by
  set c := M.toCoxeterSystem.wordProd l with hc
  obtain ⟨h1, h2⟩ := comp_spec hmem hl hM hu O
  refine comp_eq (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) hl hmem
    ((isHorizontalElement_conj_iff hl hmem h1.1).2 h1) ?_
  rw [show c⁻¹ * comp O u * c = c⁻¹ * comp O u * c⁻¹⁻¹ by rw [inv_inv],
    show c⁻¹ * u * c = c⁻¹ * u * c⁻¹⁻¹ by rw [inv_inv], intervalSpace_conj, intervalSpace_conj,
    h2, map_inf _ (fun x y e => by
      rw [← M.titsRepresentation.self_inv_apply c x, e, Representation.self_inv_apply]), hc,
    map_inv_orbitSpan]

end HorizontalSystem

end GarsideBaxter
