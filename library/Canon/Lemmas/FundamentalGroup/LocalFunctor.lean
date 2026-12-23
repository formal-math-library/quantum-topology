/-
Functors on a fundamental groupoid from morphisms between nearby points.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UnitInterval

/-!
# Functors on a fundamental groupoid from local morphisms

Let an object be given at every point of a space and, for each member of an open cover, a
morphism between any two points, so that inside the member these morphisms compose and near each
point the morphisms of two members agree. Along a path they compose to the morphism of the path,
which depends only on its homotopy class: a functor on the fundamental groupoid.

## Main definitions and results

* `FundamentalGroupoid.LocalFunctor`: the local data.
* `FundamentalGroupoid.LocalFunctor.toFunctor`: the functor, with `toFunctor_map_of_forall_mem`.
-/

open CategoryTheory Set unitInterval Topology

namespace FundamentalGroupoid

universe u v w

variable {X : Type u} [TopologicalSpace X] {C : Type v} [Category.{w} C] {ι : Type*}

/-- An object at every point and, for each member of an open cover, morphisms which compose inside
it and agree with those of the other members near each point. -/
structure LocalFunctor (ι : Type*) (obj : X → C) where
  /-- The members of the cover. -/
  sets : ι → Set X
  isOpen : ∀ i, IsOpen (sets i)
  exists_mem : ∀ x, ∃ i, x ∈ sets i
  /-- The morphisms of a member, which matter between its points only. -/
  map : ι → ∀ x y, obj x ⟶ obj y
  map_self : ∀ i x, map i x x = 𝟙 (obj x)
  map_comp : ∀ i, ∀ x ∈ sets i, ∀ y ∈ sets i, ∀ z ∈ sets i, map i x y ≫ map i y z = map i x z
  map_agree : ∀ i j, ∀ x ∈ sets i, x ∈ sets j →
    ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ z ∈ W, map i y z = map j y z

namespace LocalFunctor

variable {obj : X → C} (L : LocalFunctor ι obj) {a b c : X}

/-- A potential along a path: the morphisms from the start to its points, composed from the
local morphisms. -/
def IsPotential (γ : Path a b) (φ : ∀ t : I, obj a ⟶ obj (γ t)) : Prop :=
  φ 0 = eqToHom (congrArg obj γ.source.symm) ∧
    ∀ i, ∀ s t : I, s ≤ t → (∀ r ∈ Icc s t, γ r ∈ L.sets i) →
      φ t = φ s ≫ L.map i (γ s) (γ t)

theorem map_congr (i : ι) {x x' y y' : X} (hx : x = x') (hy : y = y') :
    L.map i x y = eqToHom (congrArg obj hx) ≫ L.map i x' y' ≫ eqToHom (congrArg obj hy.symm) := by
  subst hx hy
  simp

/-- Two members give the same morphism along a stretch of a path inside both. -/
theorem map_eq_of_forall_mem (γ : Path a b) {s t : I} (hst : s ≤ t) (i j : ι)
    (hi : ∀ r ∈ Icc s t, γ r ∈ L.sets i) (hj : ∀ r ∈ Icc s t, γ r ∈ L.sets j) :
    L.map i (γ s) (γ t) = L.map j (γ s) (γ t) := by
  have hs : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have : PreconnectedSpace (Icc s t) := Subtype.preconnectedSpace isPreconnected_Icc
  have hloc : IsLocallyConstant
      fun r : Icc s t => L.map i (γ s) (γ r) = L.map j (γ s) (γ r) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun r₀ => ?_
    obtain ⟨W, hW, h⟩ := L.map_agree i j _ (hi r₀ r₀.2) (hj r₀ r₀.2)
    have hc : Continuous fun r : Icc s t => γ r := γ.continuous.comp continuous_subtype_val
    filter_upwards [hc.continuousAt.preimage_mem_nhds hW] with r hr
    have h₀ : γ r₀ ∈ W := mem_of_mem_nhds hW
    refine propext ⟨fun e => ?_, fun e => ?_⟩
    · rw [← L.map_comp i _ (hi s hs) _ (hi r r.2) _ (hi r₀ r₀.2), e, h _ hr _ h₀,
        L.map_comp j _ (hj s hs) _ (hj r r.2) _ (hj r₀ r₀.2)]
    · rw [← L.map_comp i _ (hi s hs) _ (hi r₀ r₀.2) _ (hi r r.2), e, h _ h₀ _ hr,
        L.map_comp j _ (hj s hs) _ (hj r₀ r₀.2) _ (hj r r.2)]
  exact cast (hloc.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, hst, le_rfl⟩)
    ((L.map_self i _).trans (L.map_self j _).symm)

theorem exists_subdivision (γ : Path a b) :
    ∃ p : ℕ → I, p 0 = 0 ∧ Monotone p ∧ (∃ m, ∀ n ≥ m, p n = 1) ∧
      ∀ n, ∃ i, ∀ r ∈ Icc (p n) (p (n + 1)), γ r ∈ L.sets i := by
  obtain ⟨p, h0, hm, h1, hU⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' L.sets i)
    (fun i => (L.isOpen i).preimage γ.continuous) fun t _ => mem_iUnion.2 (L.exists_mem (γ t))
  exact ⟨p, h0, hm, h1, fun n => (hU n).imp fun i h r hr => h hr⟩

theorem isPotential_unique {γ : Path a b} {φ ψ : ∀ t : I, obj a ⟶ obj (γ t)}
    (hφ : L.IsPotential γ φ) (hψ : L.IsPotential γ ψ) (t : I) : φ t = ψ t := by
  obtain ⟨p, h0, hm, ⟨m, h1⟩, hU⟩ := L.exists_subdivision γ
  have key : ∀ n, ∀ t ≤ p n, φ t = ψ t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      obtain rfl : t = 0 := le_antisymm (h0 ▸ ht) nonneg'
      rw [hφ.1, hψ.1]
    | succ n ih =>
      intro t ht
      rcases le_total t (p n) with h | h
      · exact ih t h
      · obtain ⟨i, hr⟩ := hU n
        have hI : ∀ r ∈ Icc (p n) t, γ r ∈ L.sets i := fun r hr' => hr r ⟨hr'.1, hr'.2.trans ht⟩
        rw [hφ.2 i _ _ h hI, hψ.2 i _ _ h hI, ih _ le_rfl]
  exact key m t (h1 m le_rfl ▸ le_one')

theorem exists_isPotential (γ : Path a b) : ∃ φ, L.IsPotential γ φ := by
  obtain ⟨p, h0, hm, ⟨m, h1⟩, hU⟩ := L.exists_subdivision γ
  obtain ⟨i₀, -⟩ := L.exists_mem a
  have key : ∀ n, ∃ φ : ∀ t : I, obj a ⟶ obj (γ t),
      φ 0 = eqToHom (congrArg obj γ.source.symm) ∧
        ∀ i, ∀ s t : I, s ≤ t → t ≤ p n → (∀ r ∈ Icc s t, γ r ∈ L.sets i) →
          φ t = φ s ≫ L.map i (γ s) (γ t) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun t => eqToHom (congrArg obj γ.source.symm) ≫ L.map i₀ (γ 0) (γ t),
        by simp only [L.map_self, Category.comp_id], fun i s t hst ht _ => ?_⟩
      obtain rfl : t = 0 := le_antisymm (h0 ▸ ht) nonneg'
      obtain rfl : s = 0 := le_antisymm hst nonneg'
      simp [L.map_self]
    | succ n ih =>
      obtain ⟨φ, hφ0, hφ⟩ := ih
      obtain ⟨j, hr⟩ := hU n
      classical
      refine ⟨fun t => if t ≤ p n then φ t else φ (p n) ≫ L.map j (γ (p n)) (γ t),
        by simp only [if_pos nonneg']; exact hφ0, fun i s t hst ht hI => ?_⟩
      by_cases htn : t ≤ p n
      · simp only [if_pos htn, if_pos (hst.trans htn)]
        exact hφ i s t hst htn hI
      · have hn : p n ≤ t := (not_le.1 htn).le
        simp only [if_neg htn]
        have hV : ∀ {u}, p n ≤ u → u ≤ t → ∀ r ∈ Icc u t, γ r ∈ L.sets j := fun h₁ _ r hr' =>
          hr r ⟨h₁.trans hr'.1, hr'.2.trans ht⟩
        by_cases hsn : s ≤ p n
        · simp only [if_pos hsn]
          have hI' : ∀ r ∈ Icc (p n) t, γ r ∈ L.sets i := fun r h => hI r ⟨hsn.trans h.1, h.2⟩
          rw [hφ i s (p n) hsn le_rfl fun r h => hI r ⟨h.1, h.2.trans hn⟩, Category.assoc,
            L.map_eq_of_forall_mem γ hn j i (hV le_rfl hn) hI',
            L.map_comp i _ (hI s ⟨le_rfl, hst⟩) _ (hI _ ⟨hsn, hn⟩) _ (hI t ⟨hst, le_rfl⟩)]
        · have hs : p n ≤ s := (not_le.1 hsn).le
          simp only [if_neg hsn]
          rw [Category.assoc, L.map_eq_of_forall_mem γ hst i j hI (hV hs hst),
            L.map_comp j _ (hr _ ⟨le_rfl, hm (Nat.le_succ n)⟩) _
              (hr s ⟨hs, hst.trans ht⟩) _ (hr t ⟨hn, ht⟩)]
  obtain ⟨φ, h, hφ⟩ := key m
  exact ⟨φ, h, fun i s t hst hI => hφ i s t hst (h1 m le_rfl ▸ le_one') hI⟩

/-- The potential along a path. -/
noncomputable def potential (γ : Path a b) (t : I) : obj a ⟶ obj (γ t) :=
  (L.exists_isPotential γ).choose t

theorem isPotential_potential (γ : Path a b) : L.IsPotential γ (L.potential γ) :=
  (L.exists_isPotential γ).choose_spec

/-- The morphism of a path. -/
noncomputable def pathHom (γ : Path a b) : obj a ⟶ obj b :=
  L.potential γ 1 ≫ eqToHom (congrArg obj γ.target)

theorem pathHom_eq {γ : Path a b} {φ : ∀ t : I, obj a ⟶ obj (γ t)} (h : L.IsPotential γ φ) :
    L.pathHom γ = φ 1 ≫ eqToHom (congrArg obj γ.target) := by
  rw [pathHom, L.isPotential_unique (L.isPotential_potential γ) h]

theorem eqToHom_map (i : ι) {x x' y y' : X} (hx : x = x') (hy : y = y') :
    eqToHom (congrArg obj hx) ≫ L.map i x' y' = L.map i x y ≫ eqToHom (congrArg obj hy) := by
  subst hx hy
  simp

/-- Inside one member of the cover the morphism of a path is the given one. -/
theorem pathHom_of_forall_mem (i : ι) (γ : Path a b)
    (h : ∀ t, γ t ∈ L.sets i) : L.pathHom γ = L.map i a b := by
  rw [pathHom, (L.isPotential_potential γ).2 i 0 1 zero_le_one fun r _ => h r,
    (L.isPotential_potential γ).1, L.eqToHom_map i γ.source.symm γ.target.symm, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem pathHom_refl (x : X) : L.pathHom (Path.refl x) = 𝟙 (obj x) := by
  obtain ⟨i, hx⟩ := L.exists_mem x
  rw [L.pathHom_of_forall_mem i _ fun _ => hx, L.map_self]

omit [TopologicalSpace X] in
theorem forall_mem_of_image {γ : I → X} {ε : I → X} {f : I → I}
    (hf : Continuous f) {s t : I} (hst : s ≤ t) (he : ∀ w ∈ Icc s t, ε w = γ (f w)) {U : Set X}
    (h : ∀ w ∈ Icc s t, ε w ∈ U) : ∀ r ∈ Icc (f s) (f t), γ r ∈ U := fun r hr => by
  obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc hst hf.continuousOn hr
  exact he w hw ▸ h w hw

theorem pathHom_trans (γ : Path a b) (δ : Path b c) :
    L.pathHom (γ.trans δ) = L.pathHom γ ≫ L.pathHom δ := by
  obtain ⟨hg0, hg⟩ := L.isPotential_potential γ
  obtain ⟨hd0, hd⟩ := L.isPotential_potential δ
  set ε := γ.trans δ with hε
  let f : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let g : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have hfc : Continuous f := continuous_projIcc.comp (by fun_prop)
  have hgc : Continuous g := continuous_projIcc.comp (by fun_prop)
  have hfm : Monotone f := fun u v h =>
    monotone_projIcc _ (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 h) zero_le_two)
  have hgm : Monotone g := fun u v h => monotone_projIcc _
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 h) zero_le_two) _)
  have hr' : ∀ t : I, ¬(t : ℝ) ≤ 1 / 2 → ε t = δ (g t) := fun t ht => by
    rw [hε, Path.trans_apply, dif_neg ht]
    exact congrArg δ (projIcc_of_mem _ _).symm
  have hl : ∀ t : I, (t : ℝ) ≤ 1 / 2 → ε t = γ (f t) := fun t ht => by
    rw [hε, Path.trans_apply, dif_pos ht]
    exact congrArg γ (projIcc_of_mem _ _).symm
  have hr : ∀ t : I, (1 : ℝ) / 2 ≤ (t : ℝ) → ε t = δ (g t) := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [hl t h.ge, show f t = 1 from Subtype.ext (by simp [f, ← h]),
        show g t = 0 from Subtype.ext (by simp [g, ← h]), γ.target, δ.source]
    · exact hr' t (not_le.2 h)
  let φ : ∀ t : I, obj a ⟶ obj (ε t) := fun t =>
    if ht : (t : ℝ) ≤ 1 / 2 then L.potential γ (f t) ≫ eqToHom (congrArg obj (hl t ht).symm)
    else L.pathHom γ ≫ L.potential δ (g t) ≫ eqToHom (congrArg obj (hr' t ht).symm)
  have hφl : ∀ (t : I) (ht : (t : ℝ) ≤ 1 / 2),
      φ t = L.potential γ (f t) ≫ eqToHom (congrArg obj (hl t ht).symm) := fun t ht => dif_pos ht
  have hφr : ∀ (t : I) (ht : (1 : ℝ) / 2 ≤ (t : ℝ)),
      φ t = L.pathHom γ ≫ L.potential δ (g t) ≫ eqToHom (congrArg obj (hr t ht).symm) := by
    intro t ht
    rcases ht.eq_or_lt with h | h
    · rw [hφl t h.ge, pathHom]
      have e1 : f t = 1 := Subtype.ext (by simp [f, ← h])
      have e2 : g t = 0 := Subtype.ext (by simp [g, ← h])
      generalize hl t h.ge = p1, hr t ht = p2
      revert p1 p2
      rw [e1, e2]
      intro p1 p2
      simp [hd0]
    · exact dif_neg (not_le.2 h)
  have left : ∀ i, ∀ s t : I, s ≤ t → (t : ℝ) ≤ 1 / 2 → (∀ r ∈ Icc s t, ε r ∈ L.sets i) →
      φ t = φ s ≫ L.map i (ε s) (ε t) := by
    intro i s t hst ht hI
    have hs : (s : ℝ) ≤ 1 / 2 := (Subtype.coe_le_coe.2 hst).trans ht
    rw [hφl t ht, hφl s hs, Category.assoc, L.eqToHom_map i (hl s hs).symm (hl t ht).symm,
      ← Category.assoc, ← hg i _ _ (hfm hst) (forall_mem_of_image hfc hst
        (fun w hw => hl w ((Subtype.coe_le_coe.2 hw.2).trans ht)) hI)]
  have right : ∀ i, ∀ s t : I, s ≤ t → (1 : ℝ) / 2 ≤ (s : ℝ) →
      (∀ r ∈ Icc s t, ε r ∈ L.sets i) → φ t = φ s ≫ L.map i (ε s) (ε t) := by
    intro i s t hst hs hI
    have ht : (1 : ℝ) / 2 ≤ (t : ℝ) := hs.trans (Subtype.coe_le_coe.2 hst)
    simp only [hφr t ht, hφr s hs, Category.assoc, L.eqToHom_map i (hr s hs).symm (hr t ht).symm]
    rw [← Category.assoc (L.potential δ (g s)), ← hd i _ _ (hgm hst) (forall_mem_of_image hgc
        hst (fun w hw => hr w (hs.trans (Subtype.coe_le_coe.2 hw.1))) hI)]
  have hpot : L.IsPotential ε φ := by
    refine ⟨?_, fun i s t hst hI => ?_⟩
    · rw [hφl 0 (by norm_num)]
      have e : f 0 = 0 := Subtype.ext (by simp [f])
      generalize hl 0 (show ((0 : I) : ℝ) ≤ 1 / 2 by norm_num) = p
      revert p
      rw [e]
      intro p
      simp [hg0]
    · rcases le_total (t : ℝ) (1 / 2) with ht | ht
      · exact left i s t hst ht hI
      rcases le_total (1 / 2 : ℝ) (s : ℝ) with hs | hs
      · exact right i s t hst hs hI
      · set h : I := ⟨1 / 2, by norm_num, by norm_num⟩
        have hsh : s ≤ h := hs
        have hht : h ≤ t := ht
        rw [right i h t hht le_rfl fun r hr => hI r ⟨hsh.trans hr.1, hr.2⟩,
          left i s h hsh le_rfl fun r hr => hI r ⟨hr.1, hr.2.trans hht⟩, Category.assoc,
          L.map_comp i _ (hI s ⟨le_rfl, hst⟩) _ (hI h ⟨hsh, hht⟩) _ (hI t ⟨hst, le_rfl⟩)]
  rw [L.pathHom_eq hpot, hφr 1 (by norm_num), pathHom, pathHom]
  have e : g 1 = 1 := Subtype.ext (by norm_num [g, coe_projIcc])
  generalize hr 1 (show (1 : ℝ) / 2 ≤ ((1 : I) : ℝ) by norm_num) = p
  revert p
  rw [e]
  intro p
  simp

theorem pathHom_eq_of_homotopic {γ γ' : Path a b} (h : γ.Homotopic γ') :
    L.pathHom γ = L.pathHom γ' := by
  obtain ⟨H⟩ := h
  let Γ : I → Path a b := fun s =>
    { toFun := fun t => H (s, t)
      continuous_toFun := H.continuous.comp (Continuous.prodMk_right s)
      source' := (H.eq_fst s (by simp)).trans γ.source
      target' := (H.eq_fst s (by simp)).trans γ.target }
  suffices hloc : IsLocallyConstant fun s => L.pathHom (Γ s) by
    have h0 : Γ 0 = γ := Path.ext (funext fun t => H.apply_zero t)
    have h1 : Γ 1 = γ' := Path.ext (funext fun t => H.apply_one t)
    rw [← h0, ← h1]
    exact hloc.apply_eq_of_preconnectedSpace 0 1
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
  obtain ⟨p, h0, hm, ⟨m, h1⟩, hU⟩ := L.exists_subdivision (Γ s₀)
  choose U hr using hU
  have hcont : ∀ r, Continuous fun s => Γ s r := fun r =>
    H.continuous.comp (Continuous.prodMk_left r)
  have hnhds : ∀ᶠ s in 𝓝 s₀, ∀ n ∈ Iio m, (∀ r ∈ Icc (p n) (p (n + 1)), Γ s r ∈ L.sets (U n)) ∧
      (n + 1 < m → L.map (U n) (Γ s (p (n + 1))) (Γ s₀ (p (n + 1))) =
        L.map (U (n + 1)) (Γ s (p (n + 1))) (Γ s₀ (p (n + 1)))) := by
    refine (Filter.eventually_all_finite (finite_Iio m)).2 fun n _ => Filter.Eventually.and
      (isCompact_Icc.eventually_forall_of_forall_eventually fun r hr' =>
        ((L.isOpen _).preimage H.continuous).mem_nhds (hr n r hr')) ?_
    obtain ⟨W, hW, hWe⟩ := L.map_agree (U n) (U (n + 1)) _
      (hr n _ ⟨hm n.le_succ, le_rfl⟩) (hr (n + 1) _ ⟨le_rfl, hm (n + 1).le_succ⟩)
    filter_upwards [(hcont _).continuousAt.preimage_mem_nhds hW] with s hs _
    exact hWe _ hs _ (mem_of_mem_nhds hW)
  filter_upwards [hnhds] with s hs
  obtain ⟨hφ0, hφ⟩ := L.isPotential_potential (Γ s)
  obtain ⟨hψ0, hψ⟩ := L.isPotential_potential (Γ s₀)
  have key : ∀ n, n < m →
      L.potential (Γ s) (p (n + 1)) ≫ L.map (U n) (Γ s (p (n + 1))) (Γ s₀ (p (n + 1))) =
        L.potential (Γ s₀) (p (n + 1)) := by
    intro n hn
    have hnn : p n ≤ p (n + 1) := hm (Nat.le_succ n)
    have a₁ : Γ s (p n) ∈ L.sets (U n) := (hs n hn).1 _ ⟨le_rfl, hnn⟩
    have a₂ : Γ s (p (n + 1)) ∈ L.sets (U n) := (hs n hn).1 _ ⟨hnn, le_rfl⟩
    have b₁ : Γ s₀ (p n) ∈ L.sets (U n) := hr n _ ⟨le_rfl, hnn⟩
    have b₂ : Γ s₀ (p (n + 1)) ∈ L.sets (U n) := hr n _ ⟨hnn, le_rfl⟩
    rw [hφ _ _ _ hnn (hs n hn).1, hψ _ _ _ hnn (hr n), Category.assoc,
      L.map_comp _ _ a₁ _ a₂ _ b₂, ← L.map_comp _ _ a₁ _ b₁ _ b₂, ← Category.assoc]
    congr 1
    induction n with
    | zero =>
      rw [h0, hφ0, hψ0, L.eqToHom_map _ (Γ s).source.symm (Γ s₀).source.symm, L.map_self,
        Category.id_comp]
    | succ j ih =>
      have hjn : p j ≤ p (j + 1) := hm j.le_succ
      have hj : j < m := Nat.lt_of_succ_lt hn
      have c₁ : Γ s (p j) ∈ L.sets (U j) := (hs j hj).1 _ ⟨le_rfl, hjn⟩
      have c₂ : Γ s (p (j + 1)) ∈ L.sets (U j) := (hs j hj).1 _ ⟨hjn, le_rfl⟩
      have d₁ : Γ s₀ (p j) ∈ L.sets (U j) := hr j _ ⟨le_rfl, hjn⟩
      have d₂ : Γ s₀ (p (j + 1)) ∈ L.sets (U j) := hr j _ ⟨hjn, le_rfl⟩
      rw [← (hs j hj).2 hn, hφ _ _ _ hjn (hs j hj).1, hψ _ _ _ hjn (hr j), Category.assoc,
        L.map_comp _ _ c₁ _ c₂ _ d₂, ← L.map_comp _ _ c₁ _ d₁ _ d₂, ← Category.assoc,
        ih hj hjn c₁ c₂ d₁ d₂]
  have hend : ∀ u, Γ u (p m) = b := fun u => by rw [h1 m le_rfl]; exact (Γ u).target
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact absurd (h0.symm.trans (h1 0 le_rfl)) zero_ne_one
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk := key k k.lt_succ_self
  rw [L.map_congr _ (hend s) (hend s₀), L.map_self, Category.id_comp, eqToHom_trans] at hk
  have tr : ∀ (u : I) (q : I), q = 1 → ∀ hq : Γ u q = b,
      L.potential (Γ u) q ≫ eqToHom (congrArg obj hq) = L.pathHom (Γ u) := by
    rintro u q rfl hq
    rfl
  rw [← tr s _ (h1 _ le_rfl) (hend s), ← tr s₀ _ (h1 _ le_rfl) (hend s₀), ← hk, Category.assoc,
    eqToHom_trans]

/-- **The functor on the fundamental groupoid** of local morphisms. -/
noncomputable def toFunctor : FundamentalGroupoid X ⥤ C where
  obj x := obj x.as
  map := Quotient.lift L.pathHom fun _ _ h => L.pathHom_eq_of_homotopic h
  map_id x := L.pathHom_refl x.as
  map_comp := by
    rintro _ _ _ ⟨γ⟩ ⟨δ⟩
    exact L.pathHom_trans γ δ

/-- Inside one member of the cover it is given by the local morphisms. -/
theorem toFunctor_map_of_forall_mem (i : ι) (γ : Path a b) (h : ∀ t, γ t ∈ L.sets i) :
    L.toFunctor.map (X := ⟨a⟩) (Y := ⟨b⟩) (Path.Homotopic.Quotient.mk γ) = L.map i a b :=
  L.pathHom_of_forall_mem i γ h

end LocalFunctor

end FundamentalGroupoid
