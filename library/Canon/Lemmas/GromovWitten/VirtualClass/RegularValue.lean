/-
Regular values of stable maps to the sphere, and the fibre curves over them.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Coordinate
import Canon.Lemmas.GromovWitten.VirtualClass.Space

/-!
# Regular values of a stable map

A point of the sphere is a regular value of a stable map of degree `d` when there are `d` points
over it, none of them a node or a marked point.  All but finitely many points are regular values.
Over three regular values the fibres make the domain a stable curve, also where the map is not
constant.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.IsRegularValue`.
* `GromovWitten.FixedMaps.StableMap.NumbersFibres.curve`: the domain, marked by three fibres.

## Main results

* `GromovWitten.FixedMaps.StableMap.finite_not_isRegularValue`.
* `GromovWitten.FixedMaps.StableMap.exists_isFibreCurve`: the fibre curve over three regular values.
-/

open Function Set OnePoint StableMappingClass.Moduli
open ComplementaryLemmas.Plumbing Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- An automorphism of the sphere carries any given point to `∞`. -/
theorem exists_biholomorph_infty (q : OnePoint ℂ) :
    ∃ e : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ), e.toEquiv q = ∞ := by
  induction q using OnePoint.rec with
  | infty => exact ⟨biholRefl _, rfl⟩
  | coe z =>
    obtain ⟨e, he⟩ := (congruent_affine (m := ![(z : OnePoint ℂ)]) (m' := ![((0 : ℂ) : OnePoint ℂ)])
      one_ne_zero (b := -z) fun k => by
        fin_cases k
        exact congrArg ((↑) : ℂ → OnePoint ℂ) (by simp)).trans
      (congruent_inv (m' := ![(∞ : OnePoint ℂ)]) fun k => by fin_cases k; simp)
    exact ⟨e, he 0⟩

/-- A holomorphic map from a compact surface to the sphere that is not constant on a component takes
every value there. -/
theorem exists_mem_connectedComponent_eq {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [CompactSpace Y] {f : Y → OnePoint ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {x : Y} (hx : ∃ y ∈ connectedComponent x, f y ≠ f x) (q : OnePoint ℂ) :
    ∃ y ∈ connectedComponent x, f y = q := by
  classical
  by_contra! h
  have := ChartedSpace.locallyConnectedSpace ℂ Y
  obtain ⟨e, he⟩ := exists_biholomorph_infty q
  have hK : IsClopen (connectedComponent x) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  set u : Y → ℂ := fun y => if y ∈ connectedComponent x then coordinate (e.toEquiv (f y)) else 0
  have hne : ∀ y ∈ connectedComponent x, e.toEquiv (f y) ≠ ∞ := fun y hy h' =>
    h y hy (e.toEquiv.injective (h'.trans he.symm))
  have hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u := fun y => by
    by_cases hy : y ∈ connectedComponent x
    · refine (mdifferentiableAt_coordinate ((e.mdifferentiable_toFun _).comp y (hf y))
        (hne y hy)).congr_of_eventuallyEq ?_
      filter_upwards [hK.2.mem_nhds hy] with z hz
      exact if_pos hz
    · refine (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.1.isOpen_compl.mem_nhds hy] with z hz
      exact if_neg hz
  obtain ⟨y, hy, hyx⟩ := hx
  have h1 := hu.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy
    mem_connectedComponent
  simp only [u, if_pos hy, if_pos mem_connectedComponent] at h1
  refine hyx (e.toEquiv.injective ?_)
  rw [← coe_coordinate (hne y hy), ← coe_coordinate (hne x mem_connectedComponent), h1]

namespace StableMap

variable {g n d : ℕ}

/-- The point `q` is a **regular value** of the stable map `f`: over it there are `d` points, and
none of them is a branch of a node or a marked point. -/
def IsRegularValue (f : StableMap g n d) (q : OnePoint ℂ) : Prop :=
  (f.toFun ⁻¹' {q}).ncard = d ∧ Disjoint (f.toFun ⁻¹' {q}) f.curve.specialSet

/-- All but finitely many points of the sphere are regular values. -/
theorem finite_not_isRegularValue (f : StableMap g n d) : {q | ¬ f.IsRegularValue q}.Finite := by
  refine (f.finite_ncard_ne.union (f.curve.finite_specialSet.image f.toFun)).subset fun q hq => ?_
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact hq ⟨h.1, disjoint_left.2 fun x hx hs => h.2 ⟨x, hs, hx⟩⟩

/-- There are three different regular values off any finite set. -/
theorem exists_three_isRegularValue (f : StableMap g n d) {S : Set (OnePoint ℂ)} (hS : S.Finite) :
    ∃ q : Fin 3 → OnePoint ℂ, Injective q ∧ ∀ i, f.IsRegularValue (q i) ∧ q i ∉ S := by
  let u := (f.finite_not_isRegularValue.union hS).infinite_compl.natEmbedding
  exact ⟨fun i => u i, fun i j h => Fin.ext (u.injective (Subtype.ext h)), fun i => by
    simpa only [mem_compl_iff, mem_union, not_or, mem_ofPred_eq, not_not] using (u i).2⟩

/-- The number of points of a set in a component among the values of a family is at most the number
of indices. -/
private theorem ncard_range_inter_le {ι X : Type*} [Finite ι] (m : ι → X) (K : Set X) :
    (range m ∩ K).ncard ≤ Nat.card {i // m i ∈ K} := by
  rw [inter_comm, ← image_preimage_eq_inter_range]
  exact ncard_image_le (toFinite _)

/-- The points `x k` of the domain of `f` **number the fibres** over three different points `q i`:
over each of these there are `d` points, none of them special. -/
structure NumbersFibres (f : StableMap g n d) (q : Fin 3 → OnePoint ℂ)
    (x : Fin (3 * d) → f.curve.carrier) : Prop where
  injective_value : Injective q
  injective : Injective x
  notMem_specialSet : ∀ k, x k ∉ f.curve.specialSet
  preimage_eq : ∀ i, f.toFun ⁻¹' {q i} = range fun j => x (finProdFinEquiv (i, j))

/-- **The fibre curve**: the domain of `f`, with the points over three values as further marked
points. -/
abbrev NumbersFibres.curve {f : StableMap g n d} {q : Fin 3 → OnePoint ℂ}
    {x : Fin (3 * d) → f.curve.carrier} (h : f.NumbersFibres q x) :
    StableNodalCurve g (n + 3 * d) where
  carrier := f.curve.carrier
  compactSpace := f.curve.compactSpace
  nodes := f.curve.nodes
  node := f.curve.node
  mark := Fin.append f.curve.mark x
  injective_branch := f.curve.injective_branch
  injective_mark := Fin.append_injective_iff.2
    ⟨f.curve.injective_mark, h.injective, fun i j hij => h.notMem_specialSet j (.inr ⟨i, hij⟩)⟩
  mark_ne_branch := Fin.addCases
    (fun i p => by rw [Fin.append_left]; exact f.curve.mark_ne_branch i p)
    fun j p => by
      rw [Fin.append_right]
      exact fun hj => h.notMem_specialSet j (.inl ⟨p, hj.symm⟩)
  connected := f.connected
  genus_eq := f.genus_eq
  stable y _ := by
    set m := Fin.append f.curve.mark x
    by_cases hy : ∀ z ∈ connectedComponent y, f.toFun z = f.toFun y
    · have h1 := f.stable y hy
      have h2 := ncard_range_inter_le m (connectedComponent y)
      have h3 := ncard_range_inter_le f.curve.branch (connectedComponent y)
      have h4 : (f.curve.specialSet ∩ connectedComponent y).ncard ≤
          (range f.curve.branch ∩ connectedComponent y).ncard +
            (range m ∩ connectedComponent y).ncard := by
        refine (ncard_le_ncard ?_ (((finite_range _).inter_of_left _).union
          ((finite_range _).inter_of_left _))).trans (ncard_union_le _ _)
        rw [← union_inter_distrib_right]
        refine inter_subset_inter_left _ (union_subset_union_right _ ?_)
        rintro _ ⟨i, rfl⟩
        exact ⟨_, Fin.append_left _ _ i⟩
      have h5 : Nat.card {p : Fin f.curve.nodes × Bool // f.curve.branch p ∈ connectedComponent y} =
        Nat.card {p : Fin f.curve.nodes × Bool // (if p.2 then (f.curve.node p.1).2
          else (f.curve.node p.1).1) ∈ connectedComponent y} := rfl
      omega
    · push Not at hy
      have h1 (i : Fin 3) : ∃ k, m k ∈ connectedComponent y ∧ f.toFun (m k) = q i := by
        obtain ⟨z, hz, hzq⟩ := exists_mem_connectedComponent_eq f.mdifferentiable hy (q i)
        obtain ⟨j, rfl⟩ := (h.preimage_eq i).le hzq
        have hm : m (Fin.natAdd n (finProdFinEquiv (i, j))) = _ := Fin.append_right _ _ _
        exact ⟨_, mem_of_eq_of_mem hm hz, (congrArg f.toFun hm).trans hzq⟩
      choose k hk hkq using h1
      have h2 : Injective fun i => (⟨k i, hk i⟩ : {i // m i ∈ connectedComponent y}) :=
        fun i j hij => h.injective_value (by
          rw [← hkq, ← hkq]
          exact congrArg (fun l => f.toFun (m l.1)) hij)
      have h3 := Nat.card_le_card_of_injective _ h2
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h3
      omega

section

variable {f : StableMap g n d} {q : Fin 3 → OnePoint ℂ} {x : Fin (3 * d) → f.curve.carrier}

theorem NumbersFibres.mark_castAdd (h : f.NumbersFibres q x) (i : Fin n) :
    h.curve.mark (Fin.castAdd (3 * d) i) = f.curve.mark i :=
  Fin.append_left _ _ i

theorem NumbersFibres.mark_natAdd (h : f.NumbersFibres q x) (k : Fin (3 * d)) :
    h.curve.mark (Fin.natAdd n k) = x k :=
  Fin.append_right _ _ k

end

/-- **The fibre curve** over three regular values, with the points over these values in a given
order. -/
theorem exists_fibreCurve (f : StableMap g n d) {q : Fin 3 → OnePoint ℂ} (hq : Injective q)
    {x : Fin 3 × Fin d → f.curve.carrier} (hx : Injective x)
    (hxs : ∀ p, x p ∉ f.curve.specialSet)
    (h : ∀ i, f.toFun ⁻¹' {q i} = range fun j => x (i, j)) :
    ∃ (C : StableNodalCurve g (n + 3 * d))
      (e : RiemannSurface.Biholomorph C.carrier f.curve.carrier),
      Sym2.map e.toEquiv '' C.nodePairs = f.curve.nodePairs ∧
        (∀ i, e.toEquiv (C.mark (Fin.castAdd (3 * d) i)) = f.curve.mark i) ∧
          ∀ p, e.toEquiv (C.mark (Fin.natAdd n (finProdFinEquiv p))) = x p := by
  have h' : f.NumbersFibres q (x ∘ finProdFinEquiv.symm) :=
    ⟨hq, hx.comp finProdFinEquiv.symm.injective, fun k => hxs _, fun i => by simp [h]⟩
  exact ⟨h'.curve, biholRefl _, (congrArg (· '' _) Sym2.map_id).trans (image_id _),
    h'.mark_castAdd, fun p =>
      (h'.mark_natAdd _).trans (congrArg x (finProdFinEquiv.symm_apply_apply p))⟩

/-- The points over regular values can be numbered. -/
theorem exists_fibre_eq_range (f : StableMap g n d) (hd : 0 < d) {q : Fin 3 → OnePoint ℂ}
    (hq : Injective q) (h : ∀ i, f.IsRegularValue (q i)) :
    ∃ x : Fin 3 × Fin d → f.curve.carrier, Injective x ∧ (∀ p, x p ∉ f.curve.specialSet) ∧
      ∀ i, f.toFun ⁻¹' {q i} = range fun j => x (i, j) := by
  have hfin (i : Fin 3) : Finite (f.toFun ⁻¹' {q i}) :=
    (finite_of_ncard_pos (by rw [(h i).1]; exact hd)).to_subtype
  let E (i : Fin 3) : (f.toFun ⁻¹' {q i}) ≃ Fin d := Finite.equivFinOfCardEq (h i).1
  have hx (p : Fin 3 × Fin d) : f.toFun ((E p.1).symm p.2) = q p.1 := ((E p.1).symm p.2).2
  refine ⟨fun p => (E p.1).symm p.2, fun p p' hp => ?_, fun p => disjoint_left.1 (h p.1).2 (hx p),
    fun i => ?_⟩
  · have h1 : p.1 = p'.1 := hq ((hx p).symm.trans ((congrArg f.toFun hp).trans (hx p')))
    obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := p'
    obtain rfl : i = i' := h1
    exact congrArg (Prod.mk i) ((E i).symm.injective (Subtype.ext hp))
  · ext z
    exact ⟨fun hz => ⟨E i ⟨z, hz⟩, by simp⟩, by rintro ⟨j, rfl⟩; exact hx (i, j)⟩

/-- **The fibre curve** over three regular values exists. -/
theorem exists_isFibreCurve (f : StableMap g n d) (hd : 0 < d) {q : Fin 3 → OnePoint ℂ}
    (hq : Injective q) (h : ∀ i, f.IsRegularValue (q i)) : ∃ C, IsFibreCurve f q C := by
  obtain ⟨x, hx, hxs, hxq⟩ := f.exists_fibre_eq_range hd hq h
  obtain ⟨C, e, h1, h2, h3⟩ := f.exists_fibreCurve hq hx hxs hxq
  exact ⟨C, e, h1, h2, fun i => (hxq i).trans (congrArg range (funext fun j => (h3 (i, j)).symm))⟩

/-- The values over which there is a fibre curve are regular. -/
theorem IsFibreCurve.isRegularValue {f : StableMap g n d} {q : Fin 3 → OnePoint ℂ}
    {C : StableNodalCurve g (n + 3 * d)} (h : IsFibreCurve f q C) (i : Fin 3) :
    f.IsRegularValue (q i) := by
  obtain ⟨e, h1, h2, h3⟩ := h
  have hinj : Injective fun j : Fin d =>
      e.toEquiv (C.mark (Fin.natAdd n (finProdFinEquiv (i, j)))) := fun j j' hj => by
    have := Fin.natAdd_injective _ _ (C.injective_mark (e.toEquiv.injective hj))
    exact congrArg Prod.snd (finProdFinEquiv.injective this)
  refine ⟨?_, disjoint_left.2 fun x hx hs => ?_⟩
  · rw [h3, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_fin]
  · obtain ⟨j, rfl⟩ := (h3 i).le hx
    rcases hs with ⟨p, hp⟩ | ⟨k, hk⟩
    · obtain ⟨z, ⟨k, rfl⟩, hk⟩ := h1.ge (mem_range_self p.1)
      have h4 : f.curve.branch p ∈ s((f.curve.node p.1).1, (f.curve.node p.1).2) := by
        rw [NodalCurve.branch]
        split_ifs <;> simp
      rw [← hk, Sym2.map_mk, Sym2.mem_iff, hp] at h4
      rcases h4 with h4 | h4
      · exact C.mark_ne_branch _ (k, false) (e.toEquiv.injective h4)
      · exact C.mark_ne_branch _ (k, true) (e.toEquiv.injective h4)
    · rw [← h2] at hk
      have := C.injective_mark (e.toEquiv.injective hk)
      have h4 := congrArg Fin.val this
      simp at h4
      omega

end StableMap

end GromovWitten.FixedMaps
