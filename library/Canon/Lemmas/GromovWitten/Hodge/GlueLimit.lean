/-
Gluings of converging stable curves.
-/
import Canon.Lemmas.GromovWitten.Hodge.Gluing
import Canon.Lemmas.GromovWitten.Hodge.NearLimit
import Canon.Lemmas.GromovWitten.Hodge.PullbackLimit
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingContinuity

/-!
# Gluings of converging stable curves

When the curves of a gluing converge by maps, then the glued curves converge by the glued maps.

## Main definitions

* `RiemannSurface.IsGluingBy`: maps that show a stable curve as a gluing with labels.

## Main results

* `RiemannSurface.IsGluingBy.isNearlyWithinBy`: a gluing of curves nearly within others.
* `GromovWitten.IsNearLimit.glue`: gluings of converging curves converge.
-/

open Filter Function Metric Set Topology RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

section Embedding

variable {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace Y'] [ChartedSpace ℂ X] [ChartedSpace ℂ X'] [ChartedSpace ℂ Y]
  [ChartedSpace ℂ Y'] [RiemannSurface X] [RiemannSurface X'] [RiemannSurface Y] [RiemannSurface Y']
  {i : X → Y} {k : X' → Y'} {h : X → X'} {H : Y → Y'} {x : X}

/-- A map that is given by a smooth map of open subsurfaces is smooth. -/
theorem contMDiffAt_of_comp_eq (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hie : IsOpenEmbedding i)
    (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k) (hH : ∀ x, H (i x) = k (h x))
    (hx : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h x) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H (i x) := by
  have : Nonempty X := ⟨x⟩
  have hr : range i ∈ 𝓝 (i x) := hie.isOpen_range.mem_nhds (mem_range_self x)
  have hinv : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (invFun i) (i x) :=
    ((contMDiffOn_real_of_mdifferentiableOn hie.isOpen_range
      (mdifferentiableOn_invFun hi hie)).of_le (by exact_mod_cast le_top)).contMDiffAt hr
  rw [← leftInverse_invFun hie.injective x] at hx
  refine (((contMDiff_real_of_mdifferentiable hk).contMDiffAt.comp _ hx).comp _ hinv
    ).congr_of_eventuallyEq ?_
  filter_upwards [hr] with y ⟨x', hx'⟩
  rw [← hx', hH, comp_apply, comp_apply, leftInverse_invFun hie.injective x']

/-- A map that is given by a smooth map of open subsurfaces has its dilatation. -/
theorem HasDilatationLE.of_comp_eq (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hie : IsOpenEmbedding i)
    (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k) (hke : IsOpenEmbedding k) (hH : ∀ x, H (i x) = k (h x))
    (hx : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h x) {ε : ℝ} (hd : HasDilatationLE h {x} ε) :
    HasDilatationLE H {i x} ε := by
  have : Nonempty X := ⟨x⟩
  have hr : range i ∈ 𝓝 (i x) := hie.isOpen_range.mem_nhds (mem_range_self x)
  have hinv : ∀ y, invFun i (i y) = y := leftInverse_invFun hie.injective
  have hdi := hasDilatationLE_of_leftInverse (f := invFun i) (g := i) (K := {i x}) (le_refl (0 : ℝ))
    (by rintro _ rfl; exact (mdifferentiableOn_invFun hi hie).mdifferentiableAt hr)
    (fun _ _ => hi _) (by
      rintro _ rfl
      filter_upwards [hr] with y ⟨x', hx'⟩
      rw [← hx', comp_apply, hinv, id])
  have hd₁ := HasDilatationLE.comp (hasDilatationLE_of_isOpenEmbedding hk hke _ le_rfl) hd
    (by rintro _ rfl; exact hx.mdifferentiableAt one_ne_zero)
    (fun _ _ => (contMDiff_real_of_mdifferentiable hk).contMDiffAt.mdifferentiableAt one_ne_zero)
    (by simp)
  have hd₂ := HasDilatationLE.comp (K := {i x}) (h := invFun i) (k := k ∘ h)
    (by rw [image_singleton, hinv]; exact hd₁) hdi
    (by
      rintro _ rfl
      exact ((contMDiffOn_real_of_mdifferentiableOn hie.isOpen_range
        (mdifferentiableOn_invFun hi hie)).contMDiffAt hr).mdifferentiableAt (by simp))
    (by
      rintro _ rfl
      rw [hinv]
      exact ((contMDiff_real_of_mdifferentiable hk).contMDiffAt.comp _ hx).mdifferentiableAt
        one_ne_zero) (by simp)
  rintro _ rfl L hL
  have heq : H =ᶠ[𝓝 (i x)] (k ∘ h) ∘ invFun i := by
    filter_upwards [hr] with y ⟨x', hx'⟩
    rw [← hx', hH, comp_apply, comp_apply, hinv]
  rw [heq.mfderiv_eq] at hL
  simpa using hd₂ (i x) rfl L hL

end Embedding

end StableMappingClass.Moduli

open StableMappingClass.Moduli

namespace RiemannSurface

variable {g n : ℕ} {C D : StableNodalCurve g n} {ι : Type} {gs ns : ι → ℕ}
  {Cs Ds : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
  {leg : Fin n → Σ v, Fin (ns v)} {i : ∀ v, (Cs v).carrier → C.carrier}
  {k : ∀ v, (Ds v).carrier → D.carrier}

/-- The maps `i v` show the stable curve `C` as the gluing of the stable curves `Cs v` along the
pairs `joins` of marked points, `leg j` becoming the marked point `j`. -/
structure IsGluingBy (C : StableNodalCurve g n) (Cs : ∀ v, StableNodalCurve (gs v) (ns v))
    (joins : Set (Sym2 (Σ v, Fin (ns v)))) (leg : Fin n → Σ v, Fin (ns v))
    (i : ∀ v, (Cs v).carrier → C.carrier) : Prop extends IsGluingMap C Cs joins i where
  /-- Each marked point keeps a label or is joined. -/
  covers : ∀ p, p ∈ range leg ∨ ∃ z ∈ joins, p ∈ z
  /-- The marked points. -/
  mark_eq : ∀ j, C.mark j = i (leg j).1 ((Cs (leg j).1).mark (leg j).2)

/-- The equivalence `e` takes the labels of the special points of a glued curve to those of the
pieces: the two of a node to those of a node or of two joined marked points. -/
structure IsGluedLabel {m : ℕ} {ms : ι → ℕ} (joins : Set (Sym2 (Σ v, Fin (ns v))))
    (leg : Fin n → Σ v, Fin (ns v))
    (e : (Fin m × Bool) ⊕ Fin n ≃ Σ v, (Fin (ms v) × Bool) ⊕ Fin (ns v)) : Prop where
  apply_inr : ∀ j, e (.inr j) = ⟨(leg j).1, .inr (leg j).2⟩
  apply_inl : ∀ k, (∃ v l b, e (.inl (k, false)) = ⟨v, .inl (l, b)⟩ ∧
      e (.inl (k, true)) = ⟨v, .inl (l, !b)⟩) ∨
    ∃ p q, s(p, q) ∈ joins ∧ e (.inl (k, false)) = ⟨p.1, .inr p.2⟩ ∧
      e (.inl (k, true)) = ⟨q.1, .inr q.2⟩

/-- Labels of one node or mark of a piece are labels of one node or mark of the glued curve. -/
theorem IsGluedLabel.eq_of_eq {m : ℕ} {ms : ι → ℕ}
    {e : (Fin m × Bool) ⊕ Fin n ≃ Σ v, (Fin (ms v) × Bool) ⊕ Fin (ns v)}
    (he : IsGluedLabel joins leg e) {a b : (Fin m × Bool) ⊕ Fin n}
    (h : (⟨(e a).1, Sum.map Prod.fst id (e a).2⟩ : Σ v, Fin (ms v) ⊕ Fin (ns v)) =
      ⟨(e b).1, Sum.map Prod.fst id (e b).2⟩) :
    Sum.map Prod.fst id a = Sum.map Prod.fst id b := by
  by_cases hne : e a = e b
  · rw [e.injective hne]
  obtain ⟨v, l, c, ha, hb⟩ : ∃ v l c, e a = ⟨v, .inl (l, c)⟩ ∧ e b = ⟨v, .inl (l, !c)⟩ := by
    generalize e a = x at h hne
    generalize e b = y at h hne
    obtain ⟨v, ⟨l, c⟩ | p⟩ := x <;> obtain ⟨w, ⟨l', c'⟩ | p'⟩ := y <;> cases h
    · refine ⟨v, l, c, rfl, ?_⟩
      cases c <;> cases c' <;> simp_all
    · exact (hne rfl).elim
  obtain ⟨k, x⟩ | j := a
  · obtain ⟨v', l', b', h1, h2⟩ | ⟨p, q, -, h1, h2⟩ := he.apply_inl k <;> cases x
    · cases h1.symm.trans ha
      rw [e.injective (hb.trans h2.symm)]
      rfl
    · cases h2.symm.trans ha
      rw [Bool.not_not] at hb
      rw [e.injective (hb.trans h1.symm)]
      rfl
    · cases h1.symm.trans ha
    · cases h2.symm.trans ha
  · cases (he.apply_inr j).symm.trans ha

/-- A set in one piece meets a union of sets in the pieces there. -/
theorem IsGluingMap.image_inter_iUnion (hi : IsGluingMap C Cs joins i) (v : ι)
    (N : Set (Cs v).carrier) (S : ∀ v, Set (Cs v).carrier) :
    i v '' N ∩ ⋃ w, i w '' S w = i v '' (N ∩ S v) := by
  refine Subset.antisymm ?_ (subset_inter (image_mono inter_subset_left)
    ((image_mono inter_subset_right).trans (subset_iUnion (fun w => i w '' S w) v)))
  rintro _ ⟨⟨x, hx, rfl⟩, hS⟩
  obtain ⟨w, y, hy, he⟩ := mem_iUnion.1 hS
  cases hi.bijective.1 (a₁ := ⟨w, y⟩) (a₂ := ⟨v, x⟩) he
  exact mem_image_of_mem _ ⟨hx, hy⟩

namespace IsGluingBy

/-- The special points of a glued curve are those of the pieces. -/
theorem special_eq (hi : IsGluingBy C Cs joins leg i) :
    C.branchSet ∪ range C.mark = ⋃ v, i v '' ((Cs v).branchSet ∪ range (Cs v).mark) := by
  simp only [union_comm _ (range _)]
  rw [← special_eq_of_partition i hi.covers, ← hi.branchSet_eq]
  exact congrArg (range · ∪ _) (funext hi.mark_eq)

/-- **The labels of the special points of a glued curve** come from those of the pieces. -/
theorem exists_isGluedLabel (hi : IsGluingBy C Cs joins leg i) :
    ∃ e : (Fin C.nodes × Bool) ⊕ Fin n ≃ Σ v, (Fin (Cs v).nodes × Bool) ⊕ Fin (ns v),
      IsGluedLabel joins leg e ∧
        ∀ s, specialPoint C s = i (e s).1 (specialPoint (Cs (e s).1) (e s).2) := by
  let Q : (Σ v, (Fin (Cs v).nodes × Bool) ⊕ Fin (ns v)) → C.carrier :=
    fun s => i s.1 (specialPoint (Cs s.1) s.2)
  have hQ : Injective Q := hi.bijective.1.comp
    (injective_id.sigma_map fun v => specialPoint_injective (Cs v))
  have hr : range (specialPoint C) = range Q := by
    rw [range_specialPoint, hi.special_eq, range_sigma_eq_iUnion_range]
    simp only [← range_specialPoint, ← range_comp]
    rfl
  let e := (Equiv.ofInjective _ (specialPoint_injective C)).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective Q hQ).symm)
  have he : ∀ s, Q (e s) = specialPoint C s := fun s => Equiv.apply_ofInjective_symm hQ _
  refine ⟨e, ⟨fun j => hQ ((he _).trans (hi.mark_eq j)), fun k => ?_⟩, fun s => (he s).symm⟩
  have hk : s((C.node k).1, (C.node k).2) ∈ C.nodePairs := mem_range_self k
  rw [hi.nodePairs_eq] at hk
  obtain hk | ⟨⟨p, q⟩, hz, hk⟩ := hk
  · obtain ⟨v, _, ⟨l, rfl⟩, hk⟩ := mem_iUnion.1 hk
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hk
    · exact .inl ⟨v, l, false, hQ ((he _).trans h1.symm), hQ ((he _).trans h2.symm)⟩
    · exact .inl ⟨v, l, true, hQ ((he _).trans h2.symm), hQ ((he _).trans h1.symm)⟩
  · obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hk
    · exact .inr ⟨p, q, hz, hQ ((he _).trans h1.symm), hQ ((he _).trans h2.symm)⟩
    · exact .inr ⟨q, p, Sym2.eq_swap ▸ hz, hQ ((he _).trans h2.symm), hQ ((he _).trans h1.symm)⟩

/-- A marked disc of a piece is one of the glued curve. -/
theorem isMarkedDisc (hi : IsGluingBy C Cs joins leg i) {v : ι} {A N : Set (Cs v).carrier}
    {p : (Cs v).carrier} (h : IsMarkedDisc (Cs v) A p N) :
    IsMarkedDisc C (i v '' A) (i v p) (i v '' N) := by
  obtain ⟨a, ha, rfl, rfl, rfl, hp⟩ := h
  refine ⟨(ContinuousMap.mk (i v) (hi.isOpenEmbedding v).continuous).comp a,
    (hi.isOpenEmbedding v).injective.comp ha, range_comp (i v) a, image_comp (i v) a _, rfl, ?_⟩
  rw [hi.special_eq, hi.image_inter_iUnion v _ fun v => (Cs v).branchSet ∪ range (Cs v).mark, hp,
    image_singleton]

/-- A neck of a piece is one of the glued curve. -/
theorem isNeck (hi : IsGluingBy C Cs joins leg i) {v : ι} {A B N : Set (Cs v).carrier}
    (h : IsNeck (Cs v) A B N) : IsNeck C (i v '' A) (i v '' B) (i v '' N) := by
  have hinj := (hi.isOpenEmbedding v).injective
  obtain ⟨a, ha, rfl, rfl, rfl, hd⟩ | ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩ := h
  · refine .inl ⟨(ContinuousMap.mk (i v) (hi.isOpenEmbedding v).continuous).comp a,
      hinj.comp ha, range_comp (i v) a, image_comp (i v) a _, image_comp (i v) a _, ?_⟩
    rw [disjoint_iff_inter_eq_empty, hi.special_eq, hi.image_inter_iUnion v _ fun v =>
      (Cs v).branchSet ∪ range (Cs v).mark, hd.inter_eq, image_empty]
  · exact .inr ⟨_, _, _, _, mem_nodePairs_apply hi.nodePairs_eq hpq,
      (disjoint_image_iff hinj).2 hPQ, (image_union _ _ _).symm, hi.isMarkedDisc hP,
      hi.isMarkedDisc hQ⟩

/-- **A gluing of curves nearly within others** is nearly within their gluing. -/
theorem isNearlyWithinBy (hi : IsGluingBy C Cs joins leg i) (hk : IsGluingBy D Ds joins leg k)
    {e : (Fin C.nodes × Bool) ⊕ Fin n ≃ Σ v, (Fin (Cs v).nodes × Bool) ⊕ Fin (ns v)}
    (he : IsGluedLabel joins leg e)
    {z : ∀ v, (Fin (Cs v).nodes × Bool) ⊕ Fin (ns v) → OpenPartialHomeomorph (Cs v).carrier ℂ}
    {Z : (Σ v, (Fin (Cs v).nodes × Bool) ⊕ Fin (ns v)) → OpenPartialHomeomorph C.carrier ℂ}
    (hZ : ∀ σ w, (Z σ).symm w = i σ.1 ((z σ.1 σ.2).symm w))
    {h : ∀ v, (Cs v).carrier → (Ds v).carrier} {H : C.carrier → D.carrier}
    (hH : ∀ v x, H (i v x) = k v (h v x)) {r ε : ℝ}
    (hN : ∀ v, IsNearlyWithinBy (z v) r ε (Ds v) (h v)) :
    IsNearlyWithinBy (fun s => Z (e s)) r ε D H := by
  choose U neck cap hU hKU hh hinj hdil hfree hneck hcap hdisj hcover using hN
  have hZ : ∀ σ S, (Z σ).symm '' S = i σ.1 '' ((z σ.1 σ.2).symm '' S) := fun σ S => by
    simp only [image_image, hZ]
  have hHk : ∀ v S, H '' (i v '' S) = k v '' (h v '' S) := fun v S => by
    simp only [image_image, hH]
  have hcore : ∀ v x, i v x ∈ core (fun s => Z (e s)) r ↔ x ∈ core (z v) r := fun v x => by
    refine (e.surjective.forall (p := fun σ => i v x ∉ (Z σ).symm '' ball 0 r)).symm.trans
      ⟨fun h t ht => h ⟨v, t⟩ ((hZ _ _).symm ▸ mem_image_of_mem _ ht), fun h σ hσ => ?_⟩
    rw [hZ] at hσ
    obtain ⟨y, hy, hyx⟩ := hσ
    obtain ⟨w, t⟩ := σ
    cases hi.bijective.1 (a₁ := ⟨w, y⟩) (a₂ := ⟨v, x⟩) hyx
    exact h t hy
  have hcoreU : core (fun s => Z (e s)) r = ⋃ v, i v '' core (z v) r := by
    ext x
    obtain ⟨⟨v, x⟩, rfl⟩ := hi.bijective.2 x
    refine (hcore v x).trans ⟨fun h => mem_iUnion.2 ⟨v, x, h, rfl⟩, fun h => ?_⟩
    obtain ⟨w, y, hy, hyx⟩ := mem_iUnion.1 h
    cases hi.bijective.1 (a₁ := ⟨w, y⟩) (a₂ := ⟨v, x⟩) hyx
    exact hy
  have himg : H '' core (fun s => Z (e s)) r = ⋃ v, k v '' (h v '' core (z v) r) := by
    rw [hcoreU, image_iUnion]
    simp only [hHk]
  have hrim : ∀ σ, H '' rim (Z σ) r = k σ.1 '' (h σ.1 '' rim (z σ.1 σ.2) r) := fun σ => by
    rw [rim, hZ, hHk, rim]
  -- the pieces left out
  let R : (Σ v, Fin (Cs v).nodes ⊕ Fin (ns v)) → Set D.carrier :=
    fun x => k x.1 '' Sum.elim (neck x.1) (cap x.1) x.2
  let P : (Σ v, (Fin (Cs v).nodes × Bool) ⊕ Fin (ns v)) → Set D.carrier :=
    fun σ => R ⟨σ.1, Sum.map Prod.fst id σ.2⟩
  have hR : Pairwise (Disjoint on R) := fun x y hxy => disjoint_left.2 <| by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    obtain ⟨v, s⟩ := x
    obtain ⟨w, t⟩ := y
    cases hk.bijective.1 (a₁ := ⟨w, q⟩) (a₂ := ⟨v, p⟩) hqp
    exact disjoint_left.1 (hdisj v fun hst => hxy (congrArg (Sigma.mk v) hst)) hp hq
  have hRcore : ∀ x, R x ∩ H '' core (fun s => Z (e s)) r =
      k x.1 '' (Sum.elim (neck x.1) (cap x.1) x.2 ∩ h x.1 '' core (z x.1) r) := fun x => by
    rw [himg, hk.image_inter_iUnion]
  have hP : ∀ {a b}, Sum.map Prod.fst id a ≠ Sum.map Prod.fst id b → Disjoint (P (e a)) (P (e b)) :=
    fun hab => hR fun h => hab (he.eq_of_eq h)
  have hcap' : ∀ v p, IsMarkedDisc D (H '' rim (Z ⟨v, .inr p⟩) r) (k v ((Ds v).mark p))
      (P ⟨v, .inr p⟩) ∧ P ⟨v, .inr p⟩ ∩ H '' core (fun s => Z (e s)) r =
        H '' rim (Z ⟨v, .inr p⟩) r := fun v p => by
    rw [hrim, hRcore]
    exact ⟨hk.isMarkedDisc (hcap v p).1, congrArg (k v '' ·) (hcap v p).2⟩
  refine ⟨⋃ v, i v '' U v, fun m => P (e (.inl (m, false))) ∪ P (e (.inl (m, true))),
    fun j => P (e (.inr j)), isOpen_iUnion fun v => (hi.isOpenEmbedding v).isOpenMap _ (hU v),
    hcoreU ▸ iUnion_mono fun v => image_mono (hKU v), fun x hx => ?_, fun x hx y hy hxy => ?_,
    fun x hx => ?_, ?_, fun m => ?_, fun j => ?_, ?_, ?_⟩
  · obtain ⟨v, x, hx', rfl⟩ := mem_iUnion.1 hx
    exact (contMDiffAt_of_comp_eq (hi.mdifferentiable v) (hi.isOpenEmbedding v)
      (hk.mdifferentiable v) (hH v) ((hh v).contMDiffAt ((hU v).mem_nhds hx'))).contMDiffWithinAt
  · obtain ⟨v, x, hx', rfl⟩ := mem_iUnion.1 hx
    obtain ⟨w, y, hy', rfl⟩ := mem_iUnion.1 hy
    rw [hH, hH] at hxy
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1
      (hk.bijective.1 (a₁ := ⟨v, h v x⟩) (a₂ := ⟨w, h w y⟩) hxy)
    rw [hinj v hx' hy' (eq_of_heq h')]
  · obtain ⟨v, x, hx', rfl⟩ := mem_iUnion.1 (hcoreU ▸ hx)
    exact HasDilatationLE.of_comp_eq (hi.mdifferentiable v) (hi.isOpenEmbedding v)
      (hk.mdifferentiable v) (hk.isOpenEmbedding v) (hH v)
      ((hh v).contMDiffAt ((hU v).mem_nhds (hKU v hx')))
      ((hdil v).mono (singleton_subset_iff.2 hx') le_rfl) _ rfl
  · rw [himg, disjoint_iUnion_left]
    intro v
    rw [disjoint_iff_inter_eq_empty, hk.special_eq, hk.image_inter_iUnion v _ fun v =>
      (Ds v).branchSet ∪ range (Ds v).mark, (hfree v).inter_eq, image_empty]
  · beta_reduce
    obtain ⟨v, l, b, h1, h2⟩ | ⟨p, q, hz, h1, h2⟩ := he.apply_inl m
    · have hP' : P ⟨v, .inl (l, !b)⟩ = P ⟨v, .inl (l, b)⟩ := rfl
      rw [h1, h2, hP', union_self, hrim, hrim, hRcore]
      cases b
      · exact ⟨hk.isNeck (hneck v l).1, (congrArg (k v '' ·) (hneck v l).2).trans (image_union ..)⟩
      · exact ⟨(hk.isNeck (hneck v l).1).symm,
          (congrArg (k v '' ·) (hneck v l).2).trans ((image_union ..).trans (union_comm ..))⟩
    · have hpq : p ≠ q := by
        rintro rfl
        cases e.injective (h1.trans h2.symm)
      rw [h1, h2, union_inter_distrib_right, (hcap' _ _).2, (hcap' _ _).2]
      refine ⟨.inr ⟨_, _, _, _, mem_nodePairs_joined hk.nodePairs_eq hz, hR fun h => hpq ?_, rfl,
        (hcap' _ _).1, (hcap' _ _).1⟩, rfl⟩
      obtain ⟨v, a⟩ := p
      obtain ⟨w, b⟩ := q
      cases h
      rfl
  · beta_reduce
    rw [he.apply_inr, hk.mark_eq]
    exact hcap' _ _
  · have h1 : ∀ (m : Fin C.nodes) (s : Set D.carrier), (∀ b, Disjoint (P (e (.inl (m, b)))) s) →
        Disjoint (P (e (.inl (m, false))) ∪ P (e (.inl (m, true)))) s := fun m s h =>
      disjoint_union_left.2 ⟨h false, h true⟩
    rintro (m | j) (m' | j') hne
    · exact h1 m _ fun b => (h1 m' _ fun b' => (hP (a := .inl (m, b)) (b := .inl (m', b')) hne).symm
        ).symm
    · exact h1 m _ fun b => hP (a := .inl (m, b)) (b := .inr j') hne
    · exact (h1 m' _ fun b => (hP (a := .inr j) (b := .inl (m', b)) hne).symm).symm
    · exact hP (a := .inr j) (b := .inr j') hne
  · have hPe : ∀ σ, P σ ⊆ (⋃ m, (P (e (.inl (m, false))) ∪ P (e (.inl (m, true))))) ∪
        ⋃ j, P (e (.inr j)) := fun σ => by
      obtain ⟨⟨m, _ | _⟩ | j, rfl⟩ := e.surjective σ
      exacts [fun y hy => .inl (mem_iUnion.2 ⟨m, .inl hy⟩),
        fun y hy => .inl (mem_iUnion.2 ⟨m, .inr hy⟩), fun y hy => .inr (mem_iUnion.2 ⟨j, hy⟩)]
    rw [union_assoc]
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨⟨v, y⟩, rfl⟩ := hk.bijective.2 y
    obtain (hy | hy) | hy := (hcover v).symm.subset (mem_univ y)
    · exact .inl (himg ▸ mem_iUnion.2 ⟨v, mem_image_of_mem _ hy⟩)
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hy
      exact .inr (hPe ⟨v, .inl (l, false)⟩ (mem_image_of_mem _ hl))
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hy
      exact .inr (hPe ⟨v, .inr p⟩ (mem_image_of_mem _ hp))

end IsGluingBy

end RiemannSurface

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n} {ι : Type} [Finite ι]
  {gs ns : ι → ℕ} {Cs : ∀ v, StableNodalCurve (gs v) (ns v)}
  {Ds : ∀ v, ℕ → StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
  {leg : Fin n → Σ v, Fin (ns v)} {i : ∀ v, (Cs v).carrier → C.carrier}
  {k : ∀ a v, (Ds v a).carrier → (D a).carrier} {h : ∀ v a, (Cs v).carrier → (Ds v a).carrier}
  {H : ∀ a, C.carrier → (D a).carrier}

/-- **Gluings of converging curves converge** by the glued maps. -/
theorem IsNearLimit.glue (hi : IsGluingBy C Cs joins leg i)
    (hk : ∀ a, IsGluingBy (D a) (fun v => Ds v a) joins leg (k a))
    (hH : ∀ a v x, H a (i v x) = k a v (h v a x)) (hN : ∀ v, IsNearLimit (Cs v) (Ds v) (h v)) :
    IsNearLimit C D H := by
  choose z hz hev using hN
  have := fun v => nonempty_carrier (Cs v)
  obtain ⟨e, he, hes⟩ := hi.exists_isGluedLabel
  let Z : (Σ v, (Fin (Cs v).nodes × Bool) ⊕ Fin (ns v)) → OpenPartialHomeomorph C.carrier ℂ :=
    fun σ => imageCoordinate (hi.isOpenEmbedding σ.1) (z σ.1 σ.2)
  have hZ : Pairwise (Disjoint on fun σ => (Z σ).symm '' closedBall 0 1) := by
    rintro ⟨v, x⟩ ⟨w, y⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    obtain ⟨rfl, hqp⟩ := Sigma.mk.inj_iff.1 (hi.bijective.1 (a₁ := ⟨w, (z w y).symm q⟩)
      (a₂ := ⟨v, (z v x).symm p⟩) hqp)
    exact disjoint_left.1 ((hz w).2 fun h => hne (congrArg (Sigma.mk w) h)) (mem_image_of_mem _ hp)
      ⟨q, hq, eq_of_heq hqp⟩
  refine ⟨fun s => Z (e s), ⟨fun s => ?_, fun s t hst => hZ (e.injective.ne hst)⟩,
    fun r hr ε hε => (eventually_all.2 fun v => hev v r hr ε hε).mono fun a ha =>
      hi.isNearlyWithinBy (hk a) he (fun _ _ => rfl) (hH a) ha⟩
  obtain ⟨h1, h2, h3, h4⟩ := (hz (e s).1).1 (e s).2
  rw [hes]
  have he' := hi.isOpenEmbedding (e s).1
  exact ⟨imageCoordinate_mem he' _ (hi.mdifferentiable _) h1,
    (apply_mem_source_imageCoordinate he' _).2 h2, (imageCoordinate_apply he' _ _).trans h3,
    (target_imageCoordinate he' _).symm ▸ h4⟩

end GromovWitten

end
