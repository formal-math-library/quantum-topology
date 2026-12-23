/-
Regular differentials when a marked point is forgotten.
-/
import Canon.Lemmas.GromovWitten.Hodge.Dimension
import Canon.Lemmas.GromovWitten.Hodge.Restriction
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation

/-!
# Regular differentials when a marked point is forgotten

When the last marked point of a stable curve is forgotten, its component may be contracted: a sphere
with two more special points.  Regular differentials restrict to the stabilised curve, since their
residues on the sphere add up to zero, and the restriction is an isomorphism: a differential that
vanishes off the sphere has no residues on it, so it vanishes there too.

## Main definitions

* `RiemannSurface.forgetForms`: restriction of regular differentials to the stabilisation.

## Main results

* `RiemannSurface.isPullbackAt_forgetForms`.
* `RiemannSurface.forgetForms_regularMap`: restriction commutes with isomorphisms.
-/

open Filter Set Topology Function Module StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {g n : ℕ}

/-! ### Residues on a stable curve -/

section Residues

variable {C : StableNodalCurve g n} (θ : regularOneForms C.node) {r : C.carrier → ℂ}

/-- Residues at the two branches of a node are opposite. -/
theorem residue_eq_neg_of_mem_nodePairs
    (hr : ∀ x, HasSimpleResidue (θ : atlas ℂ C.carrier → ℂ → ℂ) x (r x)) {x y : C.carrier}
    (h : s(x, y) ∈ C.nodePairs) : r x = -r y := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨s, h1, h2⟩ := θ.2.2 k
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hk
  · rw [(hr _).unique h1, (hr _).unique h2, neg_neg]
  · rw [(hr _).unique h1, (hr _).unique h2]

/-- **The residue theorem**: the residues in a closed and open part add up to zero. -/
theorem sum_residue_branches_eq_zero
    (hr : ∀ x, HasSimpleResidue (θ : atlas ℂ C.carrier → ℂ → ℂ) x (r x)) {P : Set C.carrier}
    (hP : IsClopen P) {S : Finset C.carrier} (hS : C.branchSet ∩ P = S) : ∑ x ∈ S, r x = 0 := by
  classical
  have := C.compactSpace
  have h := sum_residue_eq_zero (b := (Subtype.val : (finite_branchSet C).toFinset → C.carrier))
    Subtype.val_injective hP (θ := θ) (r := fun x => r x) (fun e z hz hb =>
      differentiableAt_of_mem_regularOneForms θ.2 e hz fun h => hb (by
        rw [Subtype.range_coe_subtype]
        exact (finite_branchSet C).mem_toFinset.2 h)) (fun e e' z hz _ => (θ.2.1 e e').2.2 z hz)
    fun x => hr x
  rw [Finset.sum_filter, Finset.sum_coe_sort (finite_branchSet C).toFinset
    fun x => if x ∈ P then r x else 0, ← Finset.sum_filter] at h
  rw [← h]
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  rw [← Finset.mem_coe, ← hS, Finset.mem_filter, (finite_branchSet C).mem_toFinset]
  rfl

/-- **A regular differential without residues on a component of genus zero** vanishes there. -/
theorem coefficient_eq_zero_of_genus_eq_zero {x₀ : C.carrier}
    (hg : Surface.genus (connectedComponent x₀) = 0) (h0 : ∀ x ∈ connectedComponent x₀,
      HasSimpleResidue (θ : atlas ℂ C.carrier → ℂ → ℂ) x 0) {x : C.carrier}
    (hx : x ∈ connectedComponent x₀) (hxb : x ∉ C.branchSet) :
    coefficient (chartAt ℂ x) x (θ : atlas ℂ C.carrier → ℂ → ℂ) = 0 := by
  have := C.compactSpace
  have hP := isClopen_component C x₀
  let U : TopologicalSpace.Opens C.carrier := ⟨connectedComponent x₀, hP.isOpen⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  have hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → C.carrier) :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero
  have he : IsOpenEmbedding (Subtype.val : U → C.carrier) := U.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨η, hη⟩ := exists_isPullbackAt (nodeY := (Empty.elim : Empty → U × U)) hi he θ.2
    (fun y _ => h0 y y.2) fun k => k.elim
  have hη0 : η ∈ LinearMap.range (toRegularOneForms (Empty.elim : Empty → U × U)) := by
    rw [range_toRegularOneForms]
    exact Subsingleton.elim _ _
  obtain ⟨ζ, rfl⟩ := hη0
  have : Subsingleton (holomorphicOneForms U) := finrank_zero_iff.1 <| by
    rw [finrank_holomorphicOneForms]
    exact hg
  have h1 := hη ⟨x, hx⟩ (by rintro (⟨k, -⟩ | ⟨k, -⟩) <;> exact k.elim) hxb
  rw [Subsingleton.elim ζ 0, map_zero] at h1
  exact (h1.coefficient_eq_coefficient hi he isPullbackAt_zero).trans (map_zero _)

end Residues

end RiemannSurface

namespace StableMappingClass.Moduli

open RiemannSurface

variable {g n : ℕ} {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n}
  {i : C.carrier → C'.carrier}

/-- Two branches on a component with three special points, one of them the last marked point, are
all branches there. -/
theorem eq_or_eq_of_ncard_eq_three
    (h : ((range C'.mark ∪ C'.branchSet) ∩ connectedComponent (C'.mark (Fin.last n))).ncard = 3)
    {p q : C'.carrier} (hpq : p ≠ q)
    (hp : p ∈ C'.branchSet ∩ connectedComponent (C'.mark (Fin.last n)))
    (hq : q ∈ C'.branchSet ∩ connectedComponent (C'.mark (Fin.last n))) {x : C'.carrier}
    (hx : x ∈ C'.branchSet ∩ connectedComponent (C'.mark (Fin.last n))) : x = p ∨ x = q := by
  rw [ncard_special_eq] at h
  have h1 : ({p, q} : Set C'.carrier) = otherSpecial C' :=
    eq_of_subset_of_ncard_le (insert_subset ⟨Or.inr hp.1, hp.2⟩ (singleton_subset_iff.2
      ⟨Or.inr hq.1, hq.2⟩)) (by rw [ncard_pair hpq]; omega)
      (((finite_range _).union (finite_branchSet _)).inter_of_left _)
  exact h1.superset ⟨Or.inr hx.1, hx.2⟩

namespace IsStabilisationMap

/-- Branches of the stabilisation are branches. -/
theorem apply_mem_branchSet (h : IsStabilisationMap C' C i) {y : C.carrier} (hy : y ∈ C.branchSet) :
    i y ∈ C'.branchSet := by
  obtain ⟨z, hz, hyz⟩ := mem_branchSet_iff.1 hy
  have hiy : i y ∈ Sym2.map i z := Sym2.mem_map.2 ⟨y, hyz, rfl⟩
  obtain ⟨-, -, ⟨-, h1, -⟩ | ⟨P, -, -, -, -, h1, -⟩⟩ := h
  · exact mem_branchSet_iff.2 ⟨_, h1 ▸ mem_image_of_mem _ hz, hiy⟩
  · obtain ⟨h2, -⟩ | ⟨a, b, p, q, -, -, -, -, -, hap, hbq, he⟩ := h1.subset (mem_image_of_mem _ hz)
    · exact mem_branchSet_iff.2 ⟨_, h2, hiy⟩
    · rw [he] at hiy
      obtain h3 | h3 := Sym2.mem_iff.1 hiy
      · exact mem_branchSet_iff.2 ⟨_, hap, h3 ▸ Sym2.mem_mk_left _ _⟩
      · exact mem_branchSet_iff.2 ⟨_, hbq, h3 ▸ Sym2.mem_mk_left _ _⟩

/-- A branch off the stabilisation's ones is joined to a sphere without other branches, so it has no
residue. -/
theorem hasSimpleResidue_zero (h : IsStabilisationMap C' C i) (θ : regularOneForms C'.node)
    {y : C.carrier} (hy : y ∉ C.branchSet) :
    HasSimpleResidue (θ : atlas ℂ C'.carrier → ℂ → ℂ) (i y) 0 := by
  by_cases hiy : i y ∉ C'.branchSet
  · exact hasSimpleResidue_of_notMem θ.2 hiy
  choose r hr using exists_hasSimpleResidue θ.2
  suffices hri : r (i y) = 0 from hri ▸ hr (i y)
  obtain ⟨p, hp⟩ := exists_partner (not_not.1 hiy)
  have hnot : ∀ {b}, s(i y, b) ∉ Sym2.map i '' C.nodePairs := by
    rintro b ⟨z, hz, hzb⟩
    obtain ⟨y', hy', he⟩ := Sym2.mem_map.1 (hzb ▸ Sym2.mem_mk_left (i y) b)
    exact hy (mem_branchSet_iff.2 ⟨z, hz, h.2.1.injective he ▸ hy'⟩)
  obtain ⟨-, -, ⟨-, h1, -⟩ | ⟨P, rfl, -, h3, hP, h1, -⟩⟩ := h
  · exact (hnot (h1 ▸ Sym2.eq_swap ▸ hp)).elim
  have hpy : s(i y, p) ∈ C'.nodePairs := Sym2.eq_swap ▸ hp
  have hiyP := hP.subset (mem_range_self y)
  have hpP : p ∈ connectedComponent (C'.mark (Fin.last n)) := by
    by_contra hpP
    refine hnot (h1.superset (Or.inl ⟨hpy, fun q hq => ?_⟩))
    obtain rfl | rfl := Sym2.mem_iff.1 hq
    exacts [hiyP, hpP]
  have hpb : p ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, hp, Sym2.mem_mk_left _ _⟩
  suffices hS : C'.branchSet ∩ connectedComponent (C'.mark (Fin.last n)) = ({p} : Finset _) by
    have h0 := sum_residue_branches_eq_zero θ hr (isClopen_component C' _) hS
    rw [residue_eq_neg_of_mem_nodePairs θ hr hpy, ← Finset.sum_singleton r p, h0, neg_zero]
  rw [Finset.coe_singleton]
  refine Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.2 ⟨hpb, hpP⟩)
  by_contra hqp
  obtain ⟨b, hb⟩ := exists_partner hq.1
  by_cases hbP : b ∈ connectedComponent (C'.mark (Fin.last n))
  · obtain rfl | rfl := eq_or_eq_of_ncard_eq_three h3 (Ne.symm hqp) ⟨hpb, hpP⟩ hq
      ⟨mem_branchSet_iff.2 ⟨_, hb, Sym2.mem_mk_left _ _⟩, hbP⟩
    · exact hiyP (eq_of_pairs (Sym2.eq_swap ▸ hb) hpy ▸ hq.2)
    · exact not_isDiag_of_mem_nodePairs hb (Sym2.mk_isDiag_iff.2 rfl)
  · exact hnot (h1.superset (Or.inr
      ⟨i y, b, p, q, hpP, hq.2, Ne.symm hqp, hiyP, hbP, hpy, hb, rfl⟩))

/-- Regular differentials have opposite residues at the two branches of a node of the
stabilisation. -/
theorem exists_opposite_residues (h : IsStabilisationMap C' C i) (θ : regularOneForms C'.node)
    {x y : C.carrier} (hxy : s(x, y) ∈ C.nodePairs) :
    ∃ r, HasSimpleResidue (θ : atlas ℂ C'.carrier → ℂ → ℂ) (i x) r ∧
      HasSimpleResidue (θ : atlas ℂ C'.carrier → ℂ → ℂ) (i y) (-r) := by
  choose r hr using exists_hasSimpleResidue θ.2
  suffices hri : r (i y) = -r (i x) from ⟨r (i x), hr _, hri ▸ hr _⟩
  have hmem : s(i x, i y) ∈ Sym2.map i '' C.nodePairs := mem_image_of_mem _ hxy
  obtain ⟨-, -, ⟨-, h1, -⟩ | ⟨P, rfl, -, h3, hP, h1, -⟩⟩ := h
  · exact residue_eq_neg_of_mem_nodePairs θ hr (Sym2.eq_swap ▸ h1.superset hmem)
  obtain ⟨h2, -⟩ | ⟨a, b, p, q, hp, hq, hpq, ha, hb, hap, hbq, he⟩ := h1.subset hmem
  · exact residue_eq_neg_of_mem_nodePairs θ hr (Sym2.eq_swap ▸ h2)
  have hp' : p ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, hap, Sym2.mem_mk_right _ _⟩
  have hq' : q ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, hbq, Sym2.mem_mk_right _ _⟩
  classical
  have hS : C'.branchSet ∩ connectedComponent (C'.mark (Fin.last n)) = ({p, q} : Finset _) := by
    rw [Finset.coe_pair]
    exact Subset.antisymm (fun x hx => eq_or_eq_of_ncard_eq_three h3 hpq ⟨hp', hp⟩ ⟨hq', hq⟩ hx)
      (insert_subset ⟨hp', hp⟩ (singleton_subset_iff.2 ⟨hq', hq⟩))
  have h0 := sum_residue_branches_eq_zero θ hr (isClopen_component C' _) hS
  rw [Finset.sum_pair hpq] at h0
  have h4 := residue_eq_neg_of_mem_nodePairs θ hr hap
  have h5 := residue_eq_neg_of_mem_nodePairs θ hr hbq
  obtain ⟨h6, h7⟩ | ⟨h6, h7⟩ := Sym2.eq_iff.1 he
  · rw [h6, h7]
    linear_combination h5 + h4 - h0
  · rw [h6, h7]
    linear_combination h5 + h4 - h0

/-- Regular differentials restrict to the stabilisation. -/
theorem exists_isPullbackAt (h : IsStabilisationMap C' C i) (θ : regularOneForms C'.node) :
    ∃ η : regularOneForms C.node, ∀ y, i y ∉ C'.branchSet →
      IsPullbackAt i (η : atlas ℂ C.carrier → ℂ → ℂ) (θ : atlas ℂ C'.carrier → ℂ → ℂ) y := by
  obtain ⟨η, hη⟩ := RiemannSurface.exists_isPullbackAt (nodeY := C.node) h.1 h.2.1 θ.2
    (fun y hy => h.hasSimpleResidue_zero θ hy)
    fun k => h.exists_opposite_residues θ (mem_range_self k)
  exact ⟨η, fun y hy => hη y (fun h' => hy (h.apply_mem_branchSet h')) hy⟩

/-- The restriction is determined. -/
theorem eq_of_isPullbackAt (h : IsStabilisationMap C' C i) {θ : atlas ℂ C'.carrier → ℂ → ℂ}
    {η η' : regularOneForms C.node} (hη : ∀ y, i y ∉ C'.branchSet →
      IsPullbackAt i (η : atlas ℂ C.carrier → ℂ → ℂ) θ y) (hη' : ∀ y, i y ∉ C'.branchSet →
      IsPullbackAt i (η' : atlas ℂ C.carrier → ℂ → ℂ) θ y) : η = η' :=
  regularOneForms_ext_of_finite ((finite_branchSet C').preimage h.2.1.injective.injOn)
    fun y hy => (hη y hy).trans (hη' y hy).symm

/-- Restriction to the stabilisation, as a linear map. -/
def restrict (h : IsStabilisationMap C' C i) :
    regularOneForms C'.node →ₗ[ℂ] regularOneForms C.node where
  toFun θ := (h.exists_isPullbackAt θ).choose
  map_add' θ θ' := h.eq_of_isPullbackAt (h.exists_isPullbackAt (θ + θ')).choose_spec
    fun y hy => ((h.exists_isPullbackAt θ).choose_spec y hy).add
      ((h.exists_isPullbackAt θ').choose_spec y hy)
  map_smul' c θ := h.eq_of_isPullbackAt (h.exists_isPullbackAt (c • θ)).choose_spec
    fun y hy => ((h.exists_isPullbackAt θ).choose_spec y hy).smul c

/-- **A differential that vanishes on the stabilisation vanishes.** -/
theorem restrict_injective (h : IsStabilisationMap C' C i) : Injective h.restrict := by
  refine (injective_iff_map_eq_zero _).2 fun θ hθ => ?_
  have hpull : ∀ y, i y ∉ C'.branchSet →
      IsPullbackAt i (0 : atlas ℂ C.carrier → ℂ → ℂ) (θ : atlas ℂ C'.carrier → ℂ → ℂ) y :=
    fun y hy => by
      have h1 := (h.exists_isPullbackAt θ).choose_spec y hy
      rwa [show (h.exists_isPullbackAt θ).choose = 0 from hθ] at h1
  have hcoef : ∀ y, i y ∉ C'.branchSet →
      coefficient (chartAt ℂ (i y)) (i y) (θ : atlas ℂ C'.carrier → ℂ → ℂ) = 0 := fun y hy =>
    ((hpull y hy).coefficient_eq_coefficient h.1 h.2.1 isPullbackAt_zero).trans (map_zero _)
  refine regularOneForms_ext_of_finite (finite_branchSet C') fun x hx => ?_
  refine Eq.trans ?_ (map_zero _).symm
  by_cases hxi : x ∈ range i
  · obtain ⟨y, rfl⟩ := hxi
    exact hcoef y hx
  choose r hr using exists_hasSimpleResidue θ.2
  have hri : ∀ y, r (i y) = 0 := fun y => by
    have h0 : HasSimpleResidue (0 : atlas ℂ C.carrier → ℂ → ℂ) y 0 := by
      simp [HasSimpleResidue]
    exact (hr _).unique ((hasSimpleResidue_iff_of_isPullbackAt h.1 h.2.1
      (regularOneForms C.node).zero_mem θ.2 ((eventually_apply_notMem h.2.1 (finite_branchSet C')
        y).mono hpull)).1 h0)
  obtain ⟨-, -, ⟨h1, -⟩ | ⟨P, rfl, hg, h3, hP, -, -⟩⟩ := h
  · exact (hxi (h1 x)).elim
  refine coefficient_eq_zero_of_genus_eq_zero θ hg (fun p hp => ?_)
    (by_contra fun h => hxi (hP ▸ h)) hx
  suffices h0 : r p = 0 from h0 ▸ hr p
  by_cases hpb : p ∉ C'.branchSet
  · exact (hr p).unique (hasSimpleResidue_of_notMem θ.2 hpb)
  obtain ⟨b, hb⟩ := exists_partner (not_not.1 hpb)
  by_cases hbP : b ∈ range i
  · obtain ⟨y, rfl⟩ := hbP
    rw [residue_eq_neg_of_mem_nodePairs θ hr (Sym2.eq_swap ▸ hb), hri, neg_zero]
  -- otherwise the component has no branches but the two ends of a node, so it is the whole curve
  rw [hP, notMem_compl_iff] at hbP
  have hbb : b ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, hb, Sym2.mem_mk_left _ _⟩
  have hbp : b ≠ p := fun h => not_isDiag_of_mem_nodePairs hb (Sym2.mk_isDiag_iff.2 h)
  have huniv := eq_univ_of_nodePairs_subset C' (isClopen_component C' (C'.mark (Fin.last n)))
    ⟨p, hp⟩ fun z hz x hxz hxP y hyz => by
      have hz' : z = s(b, p) := by
        obtain rfl | rfl := eq_or_eq_of_ncard_eq_three h3 hbp ⟨hbb, hbP⟩ ⟨not_not.1 hpb, hp⟩
          ⟨mem_branchSet_iff.2 ⟨z, hz, hxz⟩, hxP⟩
        exacts [eq_of_mem_nodePairs hz hb hxz (Sym2.mem_mk_left _ _),
          eq_of_mem_nodePairs hz hb hxz (Sym2.mem_mk_right _ _)]
      obtain rfl | rfl := Sym2.mem_iff.1 (hz' ▸ hyz)
      exacts [hbP, hp]
  obtain ⟨y⟩ := nonempty_carrier C
  exact (hP.subset (mem_range_self y) (huniv ▸ mem_univ _)).elim

end IsStabilisationMap

end StableMappingClass.Moduli

namespace RiemannSurface

variable {g n : ℕ} {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n}
  {i : C.carrier → C'.carrier}

/-- **Differentials when a marked point is forgotten**: those of the curve are those of its
stabilisation, by restriction. -/
def forgetForms (h : IsStabilisationMap C' C i) :
    regularOneForms C'.node ≃ₗ[ℂ] regularOneForms C.node :=
  haveI := C.compactSpace
  haveI := C'.compactSpace
  h.restrict.linearEquivOfInjective h.restrict_injective
    ((finrank_regularOneForms C').trans (finrank_regularOneForms C).symm)

/-- The restriction of a differential is its pull-back. -/
theorem isPullbackAt_forgetForms (h : IsStabilisationMap C' C i) (θ : regularOneForms C'.node)
    {y : C.carrier} (hy : i y ∉ C'.branchSet) :
    IsPullbackAt i (forgetForms h θ : atlas ℂ C.carrier → ℂ → ℂ)
      (θ : atlas ℂ C'.carrier → ℂ → ℂ) y :=
  (h.exists_isPullbackAt θ).choose_spec y hy

/-- **Restriction of differentials commutes with isomorphisms.** -/
theorem forgetForms_regularMap {D' : StableNodalCurve g (n + 1)} {D : StableNodalCurve g n}
    (h : IsStabilisationMap C' C i) {k : D.carrier → D'.carrier} (h' : IsStabilisationMap D' D k)
    {H : Biholomorph C'.carrier D'.carrier} (hH : IsNodalIso C' D' H)
    {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    (hei : ∀ x, k (e.toEquiv x) = H.toEquiv (i x)) (θ : regularOneForms C'.node) :
    forgetForms h' (regularMap H hH θ) = regularMap e he (forgetForms h θ) := by
  refine h'.eq_of_isPullbackAt (fun y hy => isPullbackAt_forgetForms h' _ hy) fun y hy => ?_
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
  have hx : i x ∉ C'.branchSet := fun hx => hy (hei x ▸ hH.mem_branches hx)
  exact (isPullbackAt_forgetForms h θ hx).map he hH h.1 h.2.1 h'.1 h'.2.1 hei
    (fun hx' => hx (h.apply_mem_branchSet hx')) hx

end RiemannSurface
