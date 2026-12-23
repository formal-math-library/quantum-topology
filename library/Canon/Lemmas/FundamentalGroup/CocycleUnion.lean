/-
Cocycles on the union of two open subsets, and the implant of a cocycle through an open embedding.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.Data.Int.Order.Units

/-!
# Cocycles on a union of two open subsets

A cocycle on the paths inside a subset `s` of a space `X` (`VanKampen.IsCocycleOn`) is a
representation of the fundamental groupoid of `s`, written as a function on the paths of `X`.
This file glues such cocycles, in a form relative to the ambient space: no subspace of a subspace
appears in the statements.

## Main results

* `VanKampen.IsCocycleOn.gauge`, `VanKampen.IsCocycleOn.mono`, `VanKampen.IsCocycleOn.comap`,
  `VanKampen.IsCocycleOn.mul`: gauge transforms, restrictions, pull-backs and products of
  cocycles are cocycles.
* `VanKampen.exists_isCocycleOn_union`: a function on paths which is a cocycle on two open sets
  `U` and `V` agrees, on the paths inside `U` and on the paths inside `V`, with a cocycle on
  `U ∪ V`.
* `VanKampen.exists_isCocycleOn_union_of_eq`: two cocycles, on `U` and on `V`, which agree on the
  paths inside `U ∩ V` are the restrictions of a cocycle on `U ∪ V`.
* `VanKampen.exists_isCocycleOn_implant`: a cocycle on the complement of a closed set `C` and a
  cocycle on a model region, seen through an open embedding `φ`, which agree on the part of the
  region off a set `B`, give a cocycle on the complement of any set `C'` which is `C` off the
  image of `B` and is the model set inside the region.
* `VanKampen.exists_isCocycleOn_implant_of_loops`: the same for cocycles with values `±1` which
  are only known to agree on a family of loops of the overlap, when every cocycle of the overlap
  that is trivial on these loops is a coboundary; the model cocycle is then implanted up to a
  gauge transformation.
-/

open Set unitInterval Topology

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]

/-- The gauge transform of a cocycle on the paths inside `s` by a function `u` from the space to
the group, which sends a path `p` from `a` to `b` to `(u a)⁻¹ * Φ p * u b`, is a cocycle on the
paths inside `s`. -/
theorem IsCocycleOn.gauge {s : Set X} {Φ : ∀ a b : X, Path a b → H} (h : IsCocycleOn s Φ)
    (u : X → H) : IsCocycleOn s fun a b p => (u a)⁻¹ * Φ a b p * u b := by
  refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
  · change (u _)⁻¹ * Φ _ _ (p.trans q) * u _ =
      (u _)⁻¹ * Φ _ _ p * u _ * ((u _)⁻¹ * Φ _ _ q * u _)
    rw [h.1 p q hp hq]
    simp only [mul_assoc, mul_inv_cancel_left]
  · change (u _)⁻¹ * Φ _ _ p * u _ = (u _)⁻¹ * Φ _ _ q * u _
    rw [h.2 p q hp hq hpq]

/-- A function on paths with the same values as a cocycle on the paths inside `s` is a cocycle
on the paths inside `s`. -/
theorem IsCocycleOn.congr {s : Set X} {Φ Ψ : ∀ a b : X, Path a b → H} (h : IsCocycleOn s Φ)
    (hΨ : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ s) → Ψ _ _ p = Φ _ _ p) : IsCocycleOn s Ψ := by
  refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
  · rw [hΨ _ (Path.trans_mem hp hq), hΨ p hp, hΨ q hq, h.1 p q hp hq]
  · rw [hΨ p hp, hΨ q hq, h.2 p q hp hq hpq]

/-- A cocycle on the paths inside `t` is a cocycle on the paths inside any subset `s` of `t`. -/
theorem IsCocycleOn.mono {s t : Set X} {Φ : ∀ a b : X, Path a b → H} (h : IsCocycleOn t Φ)
    (hst : s ⊆ t) : IsCocycleOn s Φ := by
  refine ⟨fun p q hp hq => h.1 p q (fun t => hst (hp t)) fun t => hst (hq t),
    fun p q hp hq hpq => h.2 p q (fun t => hst (hp t)) (fun t => hst (hq t)) ?_⟩
  let g : C(↥s, ↥t) := ⟨inclusion hst, continuous_inclusion hst⟩
  exact Path.Homotopic.of_forall_eq (p' := (p.subtypeMk hp).map g.continuous)
    (q' := (q.subtypeMk hq).map g.continuous) (fun t => rfl) (fun t => rfl) (hpq.map g)

/-- The pull-back of a cocycle on the paths inside `s` along a continuous map `f`, which sends a
path to the value of the cocycle on its image, is a cocycle on the paths inside the preimage of
`s`. -/
theorem IsCocycleOn.comap {Y : Type*} [TopologicalSpace Y] {s : Set X}
    {Φ : ∀ a b : X, Path a b → H} (h : IsCocycleOn s Φ) {f : Y → X} (hf : Continuous f) :
    IsCocycleOn (f ⁻¹' s) fun _ _ p => Φ _ _ (p.map hf) := by
  refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
  · change Φ _ _ ((p.trans q).map hf) = _
    rw [Path.map_trans]
    exact h.1 _ _ (fun t => hp t) fun t => hq t
  · refine h.2 _ _ (fun t => hp t) (fun t => hq t) ?_
    let g : C(↥(f ⁻¹' s), ↥s) := ⟨fun y => ⟨f y.1, y.2⟩, by fun_prop⟩
    exact Path.Homotopic.of_forall_eq (p' := (p.subtypeMk hp).map g.continuous)
      (q' := (q.subtypeMk hq).map g.continuous) (fun t => rfl) (fun t => rfl) (hpq.map g)

/-- The product of two cocycles on the paths inside `s` with values in a commutative group is a
cocycle on the paths inside `s`. -/
theorem IsCocycleOn.mul {A : Type*} [CommGroup A] {s : Set X} {Φ Φ' : ∀ a b : X, Path a b → A}
    (h : IsCocycleOn s Φ) (h' : IsCocycleOn s Φ') :
    IsCocycleOn s fun a b p => Φ a b p * Φ' a b p := by
  refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
  · change Φ _ _ (p.trans q) * Φ' _ _ (p.trans q) = Φ _ _ p * Φ' _ _ p * (Φ _ _ q * Φ' _ _ q)
    rw [h.1 p q hp hq, h'.1 p q hp hq, mul_mul_mul_comm]
  · change Φ _ _ p * Φ' _ _ p = Φ _ _ q * Φ' _ _ q
    rw [h.2 p q hp hq hpq, h'.2 p q hp hq hpq]

/-- **Gluing of cocycles over two open sets.**  Let `Φ` be a function on the paths of `X` which
is a cocycle on the paths inside `U` and on the paths inside `V`, for two open sets `U` and `V`.
Then there is a cocycle on the paths inside `U ∪ V` which agrees with `Φ` on the paths inside
`U` and on the paths inside `V`. -/
theorem exists_isCocycleOn_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {Φ : ∀ a b : X, Path a b → H} (hcU : IsCocycleOn U Φ) (hcV : IsCocycleOn V Φ) :
    ∃ Ψ : ∀ a b : X, Path a b → H, IsCocycleOn (U ∪ V) Ψ ∧
      ∀ {a b : X} (p : Path a b), ((∀ t, p t ∈ U) ∨ ∀ t, p t ∈ V) → Ψ _ _ p = Φ _ _ p := by
  classical
  -- the subspace `U ∪ V`, covered by the traces of `U` and `V`
  let ι : C(↥(U ∪ V), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hU' : IsOpen (ι ⁻¹' U) := hU.preimage ι.continuous
  have hV' : IsOpen (ι ⁻¹' V) := hV.preimage ι.continuous
  have hUV' : ι ⁻¹' U ∪ ι ⁻¹' V = univ := eq_univ_of_forall fun y => y.2
  obtain ⟨Ψ', hΨ', hΨ't, hΨ'h⟩ := exists_extension hU' hV' hUV' (hcU.comap ι.continuous)
    (hcV.comap ι.continuous)
  let Ψ : ∀ a b : X, Path a b → H := fun _ _ p =>
    if hp : ∀ t, p t ∈ U ∪ V then Ψ' _ _ (p.subtypeMk hp) else 1
  have ΨW : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ U ∪ V),
      Ψ _ _ p = Ψ' _ _ (p.subtypeMk hp) := fun p hp => dif_pos hp
  refine ⟨Ψ, ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩, fun {a b} p hp => ?_⟩
  · rw [ΨW _ (Path.trans_mem hp hq), ΨW p hp, ΨW q hq, Path.subtypeMk_trans p q hp hq, hΨ't]
  · rw [ΨW p hp, ΨW q hq]
    exact hΨ'h _ _ hpq
  · have hpW : ∀ t, p t ∈ U ∪ V := fun t => hp.elim (fun h => Or.inl (h t)) fun h => Or.inr (h t)
    rw [ΨW p hpW, hΨ' (p.subtypeMk hpW) (hp.imp (fun h t => h t) fun h t => h t)]
    exact congr_of_forall_eq Φ _ _ fun t => rfl

/-- **Gluing of two cocycles which agree on the overlap.**  Let `Φ` be a cocycle on the paths
inside an open set `U` and `Φ'` a cocycle on the paths inside an open set `V`, with the same
values on the paths inside `U ∩ V`.  Then there is a cocycle on the paths inside `U ∪ V` which
agrees with `Φ` on the paths inside `U` and with `Φ'` on the paths inside `V`. -/
theorem exists_isCocycleOn_union_of_eq {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Φ' : ∀ a b : X, Path a b → H} (hcU : IsCocycleOn U Φ) (hcV : IsCocycleOn V Φ')
    (h : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ U) → (∀ t, p t ∈ V) → Φ _ _ p = Φ' _ _ p) :
    ∃ Ψ : ∀ a b : X, Path a b → H, IsCocycleOn (U ∪ V) Ψ ∧
      (∀ {a b : X} (p : Path a b), (∀ t, p t ∈ U) → Ψ _ _ p = Φ _ _ p) ∧
      ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ V) → Ψ _ _ p = Φ' _ _ p := by
  classical
  let Θ : ∀ a b : X, Path a b → H := fun _ _ p => if ∀ t, p t ∈ U then Φ _ _ p else Φ' _ _ p
  have ΘU : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ U) → Θ _ _ p = Φ _ _ p :=
    fun p hp => if_pos hp
  have ΘV : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ V) → Θ _ _ p = Φ' _ _ p := by
    intro a b p hp
    by_cases hpU : ∀ t, p t ∈ U
    · rw [ΘU p hpU, h p hpU hp]
    · exact if_neg hpU
  obtain ⟨Ψ, hΨ, hΨe⟩ := exists_isCocycleOn_union hU hV (hcU.congr ΘU) (hcV.congr ΘV)
  exact ⟨Ψ, hΨ, fun p hp => (hΨe p (Or.inl hp)).trans (ΘU p hp),
    fun p hp => (hΨe p (Or.inr hp)).trans (ΘV p hp)⟩

/-- **The implant of a model cocycle.**  Let `φ` be an open embedding of a model space `Y` in
`X`, let `O` be an open subset of `Y` and `B` a subset of `O` with closed image, and let `K` be
a closed subset of `Y`.  Let `C` be a closed subset of `X` and `C'` a subset of `X` which agrees
with `C` off the image of `B` and which is the image of `K` inside the image of `O`.  Let `Φ` be
a cocycle on the paths of `X` which avoid `C` and the image of `B`, and `μ` a cocycle on the
paths inside `O` which avoid `K`, such that `Φ` takes the value of `μ` on the image of every
path inside `O` which avoids `B` and `K`.  Then there is a cocycle on the paths of `X` which
avoid `C'` that agrees with `Φ` on the paths which avoid `C` and the image of `B`, and takes the
value of `μ` on the image of every path inside `O` which avoids `K`. -/
theorem exists_isCocycleOn_implant {Y : Type*} [TopologicalSpace Y] {φ : Y → X}
    (hφ : IsOpenEmbedding φ) {O B K : Set Y} {C C' : Set X} (hO : IsOpen O) (hBO : B ⊆ O)
    (hK : IsClosed K) (hC : IsClosed C) (hB : IsClosed (φ '' B))
    (hC' : ∀ q ∈ O, φ q ∈ C' ↔ q ∈ K) (hout : ∀ x, x ∉ φ '' B → (x ∈ C ↔ x ∈ C'))
    {Φ : ∀ a b : X, Path a b → H} (hΦ : IsCocycleOn (C ∪ φ '' B)ᶜ Φ)
    {μ : ∀ a b : Y, Path a b → H} (hμ : IsCocycleOn (O \ K) μ)
    (h : ∀ {a b : Y} (p : Path a b), (∀ t, p t ∈ (O \ B) \ K) →
      Φ _ _ (p.map hφ.continuous) = μ _ _ p) :
    ∃ Ψ : ∀ a b : X, Path a b → H, IsCocycleOn C'ᶜ Ψ ∧
      (∀ {a b : X} (p : Path a b), (∀ t, p t ∈ (C ∪ φ '' B)ᶜ) → Ψ _ _ p = Φ _ _ p) ∧
      ∀ {a b : Y} (p : Path a b), (∀ t, p t ∈ O \ K) →
        Ψ _ _ (p.map hφ.continuous) = μ _ _ p := by
  classical
  -- the inverse of `φ` on its range
  let e : Y ≃ₜ range φ := hφ.toIsEmbedding.toHomeomorph
  have he : ∀ (y : Y) (hy : φ y ∈ range φ), e.symm ⟨φ y, hy⟩ = y := fun y hy =>
    e.symm_apply_eq.2 rfl
  -- the pull-back of a path inside the range
  let pull : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ range φ),
      Path (e.symm ⟨a, by simpa using hp 0⟩) (e.symm ⟨b, by simpa using hp 1⟩) :=
    fun p hp => (p.subtypeMk hp).map e.symm.continuous
  have pull_apply : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ range φ) (t : I),
      φ (pull p hp t) = p t := fun p hp t =>
    congrArg Subtype.val (e.apply_symm_apply ⟨p t, hp t⟩)
  have pull_mem : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ range φ) {S : Set Y},
      (∀ t, p t ∈ φ '' S) → ∀ t, pull p hp t ∈ S := by
    intro a b p hp S hpS t
    obtain ⟨y, hy, hyt⟩ := hpS t
    have : pull p hp t = y := hφ.injective ((pull_apply p hp t).trans hyt.symm)
    rwa [this]
  have hVr : φ '' (O \ K) ⊆ range φ := image_subset_range _ _
  -- the model cocycle, seen in `X`
  let Φ' : ∀ a b : X, Path a b → H := fun _ _ p =>
    if hp : ∀ t, p t ∈ range φ then μ _ _ (pull p hp) else 1
  have Φ'V : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ φ '' (O \ K)),
      Φ' _ _ p = μ _ _ (pull p fun t => hVr (hp t)) := fun p hp => dif_pos fun t => hVr (hp t)
  have hcV : IsCocycleOn (φ '' (O \ K)) Φ' := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
    · rw [Φ'V _ (Path.trans_mem hp hq), Φ'V p hp, Φ'V q hq,
        ← hμ.1 _ _ (pull_mem p _ hp) (pull_mem q _ hq)]
      refine congr_of_forall_eq μ _ _ fun t => ?_
      change e.symm ⟨(p.trans q) t, _⟩ = ((pull p _).trans (pull q _)) t
      simp only [Path.trans_apply]
      split_ifs <;> rfl
    · rw [Φ'V p hp, Φ'V q hq]
      refine hμ.2 _ _ (pull_mem p _ hp) (pull_mem q _ hq) ?_
      let g : C(↥(φ '' (O \ K)), ↥(O \ K)) :=
        ⟨fun x => ⟨e.symm ⟨x.1, hVr x.2⟩, by
          obtain ⟨y, hy, hyx⟩ := x.2
          have : e.symm ⟨x.1, hVr x.2⟩ = y := by
            rw [e.symm_apply_eq]
            exact Subtype.ext hyx.symm
          rwa [this]⟩, by fun_prop⟩
      exact Path.Homotopic.of_forall_eq (p' := (p.subtypeMk hp).map g.continuous)
        (q' := (q.subtypeMk hq).map g.continuous) (fun t => rfl) (fun t => rfl) (hpq.map g)
  have Φ'φ : ∀ {a b : Y} (p : Path a b), (∀ t, p t ∈ O \ K) →
      Φ' _ _ (p.map hφ.continuous) = μ _ _ p := by
    intro a b p hp
    rw [Φ'V _ fun t => ⟨p t, hp t, rfl⟩]
    exact congr_of_forall_eq μ _ _ fun t => he (p t) _
  -- the two open sets
  have hUo : IsOpen (C ∪ φ '' B)ᶜ := (hC.union hB).isOpen_compl
  have hVo : IsOpen (φ '' (O \ K)) := hφ.isOpenMap _ (hO.sdiff hK)
  have hUV : (C ∪ φ '' B)ᶜ ∪ φ '' (O \ K) = C'ᶜ := by
    ext x
    simp only [mem_union, mem_compl_iff, not_or]
    constructor
    · rintro (⟨hxC, hxB⟩ | ⟨y, ⟨hyO, hyK⟩, rfl⟩)
      · exact fun hx => hxC ((hout x hxB).2 hx)
      · exact fun hx => hyK ((hC' y hyO).1 hx)
    · intro hx
      by_cases hxO : x ∈ φ '' O
      · obtain ⟨y, hyO, rfl⟩ := hxO
        exact Or.inr ⟨y, ⟨hyO, fun hyK => hx ((hC' y hyO).2 hyK)⟩, rfl⟩
      · have hxB : x ∉ φ '' B := fun hxB => hxO (image_mono hBO hxB)
        exact Or.inl ⟨fun hxC => hx ((hout x hxB).1 hxC), hxB⟩
  -- the two cocycles agree on the overlap
  have hov : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ (C ∪ φ '' B)ᶜ) →
      (∀ t, p t ∈ φ '' (O \ K)) → Φ _ _ p = Φ' _ _ p := by
    intro a b p hpU hpV
    have hq : ∀ t, pull p (fun t => hVr (hpV t)) t ∈ (O \ B) \ K := by
      intro t
      have h1 := pull_mem p (fun t => hVr (hpV t)) hpV t
      refine ⟨⟨h1.1, fun hB' => (hpU t) (Or.inr ⟨_, hB', pull_apply p _ t⟩)⟩, h1.2⟩
    rw [Φ'V p hpV, ← h _ hq]
    exact congr_of_forall_eq Φ _ _ fun t => (pull_apply p _ t).symm
  obtain ⟨Ψ, hΨ, hΨU, hΨV⟩ := exists_isCocycleOn_union_of_eq hUo hVo hΦ hcV hov
  rw [hUV] at hΨ
  exact ⟨Ψ, hΨ, hΨU, fun p hp => (hΨV _ fun t => ⟨p t, hp t, rfl⟩).trans (Φ'φ p hp)⟩

/-- **The implant of a model cocycle with values `±1`, up to gauge.**  In the setting of
`VanKampen.exists_isCocycleOn_implant`, let the cocycles `Φ` and `μ` have values in `{1, -1}`,
and suppose that they are only known to agree on a family of loops `m d` of the overlap, the
part of `O` off `B` and `K`, but that every cocycle of the overlap which is trivial on these
loops is a coboundary `p ↦ u a * u b`.  Then there are a cocycle `Ψ` on the paths of `X` which
avoid `C'` and a function `u` such that `Ψ` agrees with `Φ` on the paths which avoid `C` and
the image of `B`, and takes the value `u a * μ p * u b` on the image of every path `p` from `a`
to `b` inside `O` which avoids `K`; in particular the value of `μ` on every loop. -/
theorem exists_isCocycleOn_implant_of_loops {Y : Type*} [TopologicalSpace Y] {φ : Y → X}
    (hφ : IsOpenEmbedding φ) {O B K : Set Y} {C C' : Set X} (hO : IsOpen O) (hBO : B ⊆ O)
    (hK : IsClosed K) (hC : IsClosed C) (hB : IsClosed (φ '' B))
    (hC' : ∀ q ∈ O, φ q ∈ C' ↔ q ∈ K) (hout : ∀ x, x ∉ φ '' B → (x ∈ C ↔ x ∈ C'))
    {Φ : ∀ a b : X, Path a b → ℤˣ} (hΦ : IsCocycleOn (C ∪ φ '' B)ᶜ Φ)
    {μ : ∀ a b : Y, Path a b → ℤˣ} (hμ : IsCocycleOn (O \ K) μ)
    {ι : Type*} {x : ι → Y} (m : ∀ d, Path (x d) (x d))
    (hgen : ∀ Θ : ∀ a b : Y, Path a b → ℤˣ, IsCocycleOn ((O \ B) \ K) Θ →
      (∀ d, Θ _ _ (m d) = 1) →
      ∃ u : Y → ℤˣ, ∀ {a b : Y} (p : Path a b), (∀ t, p t ∈ (O \ B) \ K) → Θ _ _ p = u a * u b)
    (hm : ∀ d, Φ _ _ ((m d).map hφ.continuous) = μ _ _ (m d)) :
    ∃ (Ψ : ∀ a b : X, Path a b → ℤˣ) (u : Y → ℤˣ), IsCocycleOn C'ᶜ Ψ ∧
      (∀ {a b : X} (p : Path a b), (∀ t, p t ∈ (C ∪ φ '' B)ᶜ) → Ψ _ _ p = Φ _ _ p) ∧
      (∀ {a b : Y} (p : Path a b), (∀ t, p t ∈ O \ K) →
        Ψ _ _ (p.map hφ.continuous) = u a * μ _ _ p * u b) ∧
      ∀ {a : Y} (p : Path a a), (∀ t, p t ∈ O \ K) → Ψ _ _ (p.map hφ.continuous) = μ _ _ p := by
  -- the overlap lies in the domains of both cocycles
  have hR : (O \ B) \ K ⊆ φ ⁻¹' (C ∪ φ '' B)ᶜ := by
    rintro q ⟨⟨hqO, hqB⟩, hqK⟩ (hq | ⟨q', hq', hqq'⟩)
    · have hqB' : φ q ∉ φ '' B := fun ⟨q', hq', hqq'⟩ => hqB (hφ.injective hqq' ▸ hq')
      exact hqK ((hC' q hqO).1 ((hout _ hqB').1 hq))
    · exact hqB (hφ.injective hqq' ▸ hq')
  have hR' : (O \ B) \ K ⊆ O \ K := fun q hq => ⟨hq.1.1, hq.2⟩
  obtain ⟨u, hu⟩ := hgen _ (((hΦ.comap hφ.continuous).mono hR).mul (hμ.mono hR')) fun d => by
    change Φ _ _ ((m d).map hφ.continuous) * μ _ _ (m d) = 1
    rw [hm d, Int.units_mul_self]
  have hgauge : ∀ {a b : Y} (p : Path a b), (∀ t, p t ∈ (O \ B) \ K) →
      Φ _ _ (p.map hφ.continuous) = (u a)⁻¹ * μ _ _ p * u b := by
    intro a b p hp
    have h1 : Φ _ _ (p.map hφ.continuous) * μ _ _ p = u a * u b := hu p hp
    rw [Int.units_inv_eq_self, mul_right_comm, ← h1, mul_assoc, Int.units_mul_self, mul_one]
  obtain ⟨Ψ, hΨ, hΨU, hΨV⟩ := exists_isCocycleOn_implant hφ hO hBO hK hC hB hC' hout hΦ
    (hμ.gauge u) hgauge
  refine ⟨Ψ, u, hΨ, hΨU, fun p hp => ?_, fun p hp => ?_⟩
  · rw [hΨV p hp, Int.units_inv_eq_self]
  · rw [hΨV p hp, Int.units_inv_eq_self, mul_right_comm, Int.units_mul_self, one_mul]

end VanKampen
