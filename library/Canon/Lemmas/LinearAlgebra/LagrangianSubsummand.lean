/-
Lagrangian parts of a submodule of an orthogonal sum, in submodules of the summands.
-/
import Canon.Lemmas.LinearAlgebra.LagrangianSummand

/-!
# Lagrangian parts in submodules of the summands of an orthogonal sum

Let the module `V` with the form `β` be the orthogonal sum of `V₁` and `V₂`, with the forms `β₁`
and `β₂`, under the maps `f₁` and `f₂`.  A submodule `H₁` of `V₁` is met in `V` as the submodule
of the vectors whose first component lies in `H₁` and whose second component vanishes.

## Main results

* `LinearMap.BilinForm.isLagrangianB_restrict_comap_inf_ker_iff`: the part of a submodule `L`
  of `V` in this copy of `H₁` is Lagrangian for the restricted form exactly when the part of
  `L₁` in `H₁` is, where `L₁` is the submodule of `V₁` which `L` gives on the first summand.
* `LinearMap.BilinForm.comap_inf_comap_eq_iSup_sup_iSup`: if `L₁` and `L₂` are the sums of
  their parts in two families of submodules of `V₁` and of `V₂`, then `L₁ ⊕ L₂` is the sum of
  its parts in the copies of the submodules of both families.
* `Submodule.map_comap_inf_comap_left`, `Submodule.map_comap_inf_comap_right`: the components of
  `L₁ ⊕ L₂` are `L₁` and `L₂`.
* `Submodule.comap_inf_comap_eq_sup`, `Submodule.inf_ker_inf_inf_ker_eq_bot`: the submodule
  `L₁ ⊕ L₂` is the direct sum of its parts in the two summands.
* `Submodule.comap_span_inf_comap_span_eq_span_pair`: the direct sum of two submodules spanned
  by one vector each is spanned by two vectors.
-/

namespace LinearMap.BilinForm

variable {R V V₁ V₂ : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V₁]
  [Module R V₁] [AddCommGroup V₂] [Module R V₂]

/-- **The part of a submodule in a piece of a summand.**  Let the form `β` restrict to the form
`β₁` on the kernel of `f₂`, which `f₁` maps onto `V₁`, and let the submodule `L` consist, inside
this kernel, of the vectors which `f₁` sends into `L₁`.  Then the part of `L` in the copy of a
submodule `H₁` of `V₁`, the vectors of the kernel of `f₂` sent into `H₁`, is Lagrangian for the
restricted form exactly when the part of `L₁` in `H₁` is. -/
theorem isLagrangianB_restrict_comap_inf_ker_iff {β : LinearMap.BilinForm R V}
    {β₁ : LinearMap.BilinForm R V₁} {f₁ : V →ₗ[R] V₁} {f₂ : V →ₗ[R] V₂}
    (hsurj : ∀ a, ∃ x, f₁ x = a ∧ f₂ x = 0)
    (hβ : ∀ a b, f₂ a = 0 → β a b = β₁ (f₁ a) (f₁ b)) (H₁ L₁ : Submodule R V₁)
    (L : Submodule R V) (hL : ∀ x, f₂ x = 0 → (x ∈ L ↔ f₁ x ∈ L₁)) :
    (β.restrict (H₁.comap f₁ ⊓ LinearMap.ker f₂)).IsLagrangianB
        (L.comap (H₁.comap f₁ ⊓ LinearMap.ker f₂).subtype) ↔
      (β₁.restrict H₁).IsLagrangianB (L₁.comap H₁.subtype) := by
  rw [isLagrangianB_restrict_comap_iff, isLagrangianB_restrict_comap_iff]
  constructor
  · rintro ⟨hi, hm⟩
    refine ⟨fun a ha b hb => ?_, fun L₁' hL₁' hle hiso y hy => ?_⟩
    · obtain ⟨x, rfl, hx2⟩ := hsurj a
      obtain ⟨z, rfl, hz2⟩ := hsurj b
      have h := hi x ⟨(hL x hx2).2 ha.1, ha.2, LinearMap.mem_ker.2 hx2⟩ z
        ⟨(hL z hz2).2 hb.1, hb.2, LinearMap.mem_ker.2 hz2⟩
      rwa [hβ x z hx2] at h
    · obtain ⟨x, rfl, hx2⟩ := hsurj y
      refine (hL x hx2).1 (hm (L₁'.comap f₁ ⊓ LinearMap.ker f₂)
        (inf_le_inf_right _ (Submodule.comap_mono hL₁')) ?_ ?_ ⟨hy, LinearMap.mem_ker.2 hx2⟩)
      · rintro a ⟨haL, haH, haK⟩
        exact ⟨hle ⟨(hL a (LinearMap.mem_ker.1 haK)).1 haL, haH⟩, haK⟩
      · intro a ha b hb
        rw [hβ a b (LinearMap.mem_ker.1 ha.2)]
        exact hiso _ ha.1 _ hb.1
  · rintro ⟨hi, hm⟩
    refine ⟨fun a ha b hb => ?_, fun L' hL'H hle hiso x hx => ?_⟩
    · rw [hβ a b (LinearMap.mem_ker.1 ha.2.2)]
      exact hi _ ⟨(hL a (LinearMap.mem_ker.1 ha.2.2)).1 ha.1, ha.2.1⟩ _
        ⟨(hL b (LinearMap.mem_ker.1 hb.2.2)).1 hb.1, hb.2.1⟩
    · refine (hL x (LinearMap.mem_ker.1 (hL'H hx).2)).2
        (hm (L'.map f₁) ?_ ?_ ?_ (Submodule.mem_map_of_mem hx))
      · rintro _ ⟨z, hz, rfl⟩
        exact (hL'H hz).1
      · rintro y ⟨hy1, hy2⟩
        obtain ⟨z, rfl, hz2⟩ := hsurj y
        exact ⟨z, hle ⟨(hL z hz2).2 hy1, hy2, LinearMap.mem_ker.2 hz2⟩, rfl⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rw [← hβ a b (LinearMap.mem_ker.1 (hL'H ha).2)]
        exact hiso a ha b hb

/-- A vector of the kernel of `f₂` whose image under `f₁` lies in the sum of the parts of `L₁`
in a family of submodules lies in the sum of the parts of `L` in the copies of these
submodules. -/
theorem mem_iSup_inf_comap_inf_ker {f₁ : V →ₗ[R] V₁} {f₂ : V →ₗ[R] V₂}
    (hinj : ∀ x, f₁ x = 0 → f₂ x = 0 → x = 0) (hsurj : ∀ a, ∃ x, f₁ x = a ∧ f₂ x = 0)
    {ι : Sort*} (H₁ : ι → Submodule R V₁) (L₁ : Submodule R V₁) (L : Submodule R V)
    (hL : ∀ x, f₂ x = 0 → f₁ x ∈ L₁ → x ∈ L) {u : V} (h1 : f₁ u ∈ ⨆ i, L₁ ⊓ H₁ i)
    (h2 : f₂ u = 0) : u ∈ ⨆ i, L ⊓ ((H₁ i).comap f₁ ⊓ LinearMap.ker f₂) := by
  suffices h : ∀ y ∈ ⨆ i, L₁ ⊓ H₁ i, ∀ u, f₁ u = y → f₂ u = 0 →
      u ∈ ⨆ i, L ⊓ ((H₁ i).comap f₁ ⊓ LinearMap.ker f₂) from h _ h1 u rfl h2
  intro y hy
  induction hy using Submodule.iSup_induction' with
  | mem i y hy =>
    rintro u rfl hu
    exact Submodule.mem_iSup_of_mem i ⟨hL u hu hy.1, hy.2, LinearMap.mem_ker.2 hu⟩
  | zero =>
    intro u hu1 hu2
    rw [hinj u hu1 hu2]
    exact Submodule.zero_mem _
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    intro u hu1 hu2
    obtain ⟨u₁, hu₁, hu₁'⟩ := hsurj y₁
    have h := Submodule.add_mem _ (ih₁ u₁ hu₁ hu₁')
      (ih₂ (u - u₁) (by rw [map_sub, hu1, hu₁, add_sub_cancel_left])
        (by rw [map_sub, hu2, hu₁', sub_zero]))
    rwa [add_sub_cancel] at h

/-- **Sums of parts.**  Let `V` be the direct sum of `V₁` and `V₂` under the maps `f₁` and `f₂`.
If `L₁` is the sum of its parts in a family of submodules of `V₁` and `L₂` is the sum of its
parts in a family of submodules of `V₂`, then the submodule `L₁ ⊕ L₂` of `V` is the sum of its
parts in the copies in `V` of the submodules of the two families. -/
theorem comap_inf_comap_eq_iSup_sup_iSup {f₁ : V →ₗ[R] V₁} {f₂ : V →ₗ[R] V₂}
    (hinj : ∀ x, f₁ x = 0 → f₂ x = 0 → x = 0) (hsurj : ∀ a b, ∃ x, f₁ x = a ∧ f₂ x = b)
    {ι κ : Sort*} (H₁ : ι → Submodule R V₁) (H₂ : κ → Submodule R V₂) {L₁ : Submodule R V₁}
    {L₂ : Submodule R V₂} (h₁ : L₁ = ⨆ i, L₁ ⊓ H₁ i) (h₂ : L₂ = ⨆ j, L₂ ⊓ H₂ j) :
    L₁.comap f₁ ⊓ L₂.comap f₂ =
      (⨆ i, (L₁.comap f₁ ⊓ L₂.comap f₂) ⊓ ((H₁ i).comap f₁ ⊓ LinearMap.ker f₂)) ⊔
        ⨆ j, (L₁.comap f₁ ⊓ L₂.comap f₂) ⊓ ((H₂ j).comap f₂ ⊓ LinearMap.ker f₁) := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (iSup_le fun i => inf_le_left) (iSup_le fun j => inf_le_left))
  obtain ⟨u, hu1, hu2⟩ := hsurj (f₁ x) 0
  have hx1 : f₁ x ∈ ⨆ i, L₁ ⊓ H₁ i := by
    rw [← h₁]
    exact hx.1
  have hx2 : f₂ x ∈ ⨆ j, L₂ ⊓ H₂ j := by
    rw [← h₂]
    exact hx.2
  have hu : u ∈ ⨆ i, (L₁.comap f₁ ⊓ L₂.comap f₂) ⊓ ((H₁ i).comap f₁ ⊓ LinearMap.ker f₂) :=
    mem_iSup_inf_comap_inf_ker hinj (fun a => hsurj a 0) H₁ L₁ (L₁.comap f₁ ⊓ L₂.comap f₂)
      (fun z hz2 hz1 => ⟨hz1, show f₂ z ∈ L₂ by rw [hz2]; exact L₂.zero_mem⟩)
      (by rw [hu1]; exact hx1) hu2
  have hv : x - u ∈ ⨆ j, (L₁.comap f₁ ⊓ L₂.comap f₂) ⊓ ((H₂ j).comap f₂ ⊓ LinearMap.ker f₁) :=
    mem_iSup_inf_comap_inf_ker (fun z hz2 hz1 => hinj z hz1 hz2)
      (fun b => (hsurj 0 b).imp fun _ h => ⟨h.2, h.1⟩) H₂ L₂ (L₁.comap f₁ ⊓ L₂.comap f₂)
      (fun z hz1 hz2 => ⟨show f₁ z ∈ L₁ by rw [hz1]; exact L₁.zero_mem, hz2⟩)
      (by rw [map_sub, hu2, sub_zero]; exact hx2) (by rw [map_sub, hu1, sub_self])
  have h := Submodule.add_mem_sup hu hv
  rwa [add_sub_cancel] at h

end LinearMap.BilinForm

namespace Submodule

variable {R V V₁ V₂ : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V₁]
  [Module R V₁] [AddCommGroup V₂] [Module R V₂] {f₁ : V →ₗ[R] V₁} {f₂ : V →ₗ[R] V₂}

/-- The first components of the vectors of `L₁ ⊕ L₂` make up `L₁`. -/
theorem map_comap_inf_comap_left (hsurj : ∀ a, ∃ x, f₁ x = a ∧ f₂ x = 0) (L₁ : Submodule R V₁)
    (L₂ : Submodule R V₂) : (L₁.comap f₁ ⊓ L₂.comap f₂).map f₁ = L₁ := by
  refine le_antisymm ?_ fun a ha => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  · obtain ⟨x, rfl, hx2⟩ := hsurj a
    exact ⟨x, ⟨ha, show f₂ x ∈ L₂ by rw [hx2]; exact L₂.zero_mem⟩, rfl⟩

/-- The second components of the vectors of `L₁ ⊕ L₂` make up `L₂`. -/
theorem map_comap_inf_comap_right (hsurj : ∀ b, ∃ x, f₁ x = 0 ∧ f₂ x = b) (L₁ : Submodule R V₁)
    (L₂ : Submodule R V₂) : (L₁.comap f₁ ⊓ L₂.comap f₂).map f₂ = L₂ := by
  refine le_antisymm ?_ fun b hb => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · obtain ⟨x, hx1, rfl⟩ := hsurj b
    exact ⟨x, ⟨show f₁ x ∈ L₁ by rw [hx1]; exact L₁.zero_mem, hb⟩, rfl⟩

/-- The submodule `L₁ ⊕ L₂` is the sum of its parts in the two summands, the vectors with
vanishing second component and the vectors with vanishing first component. -/
theorem comap_inf_comap_eq_sup (hsurj : ∀ a, ∃ x, f₁ x = a ∧ f₂ x = 0) (L₁ : Submodule R V₁)
    (L₂ : Submodule R V₂) :
    L₁.comap f₁ ⊓ L₂.comap f₂ =
      (L₁.comap f₁ ⊓ L₂.comap f₂) ⊓ LinearMap.ker f₂ ⊔
        (L₁.comap f₁ ⊓ L₂.comap f₂) ⊓ LinearMap.ker f₁ := by
  refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
  obtain ⟨u, hu1, hu2⟩ := hsurj (f₁ x)
  have hu : u ∈ (L₁.comap f₁ ⊓ L₂.comap f₂) ⊓ LinearMap.ker f₂ :=
    ⟨⟨show f₁ u ∈ L₁ by rw [hu1]; exact hx.1, show f₂ u ∈ L₂ by rw [hu2]; exact L₂.zero_mem⟩,
      LinearMap.mem_ker.2 hu2⟩
  have hv : x - u ∈ (L₁.comap f₁ ⊓ L₂.comap f₂) ⊓ LinearMap.ker f₁ :=
    ⟨⟨show f₁ (x - u) ∈ L₁ by rw [map_sub, hu1, sub_self]; exact L₁.zero_mem,
      show f₂ (x - u) ∈ L₂ by rw [map_sub, hu2, sub_zero]; exact hx.2⟩,
      LinearMap.mem_ker.2 (by rw [map_sub, hu1, sub_self])⟩
  have h := Submodule.add_mem_sup hu hv
  rwa [add_sub_cancel] at h

/-- The parts of a submodule in the two summands meet in zero only. -/
theorem inf_ker_inf_inf_ker_eq_bot (hinj : ∀ x, f₁ x = 0 → f₂ x = 0 → x = 0)
    (L : Submodule R V) : (L ⊓ LinearMap.ker f₂) ⊓ (L ⊓ LinearMap.ker f₁) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  exact hinj x (LinearMap.mem_ker.1 hx.2.2) (LinearMap.mem_ker.1 hx.1.2)

/-- The direct sum of the submodules spanned by two vectors `v` and `w` of the two summands is
spanned by the vector with components `v` and `0` and the vector with components `0` and `w`. -/
theorem comap_span_inf_comap_span_eq_span_pair (hinj : ∀ x, f₁ x = 0 → f₂ x = 0 → x = 0)
    {v : V₁} {w : V₂} {a₁ a₂ : V} (h11 : f₁ a₁ = v) (h12 : f₂ a₁ = 0) (h21 : f₁ a₂ = 0)
    (h22 : f₂ a₂ = w) :
    (Submodule.span R {v}).comap f₁ ⊓ (Submodule.span R {w}).comap f₂ =
      Submodule.span R {a₁, a₂} := by
  refine le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 ha.1
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 ha.2
    have h : a = m • a₁ + n • a₂ := by
      refine sub_eq_zero.1 (hinj _ ?_ ?_)
      · rw [map_sub, map_add, map_smul, map_smul, h11, h21, smul_zero, add_zero, hm, sub_self]
      · rw [map_sub, map_add, map_smul, map_smul, h12, h22, smul_zero, zero_add, hn, sub_self]
    rw [h]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ m (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ n (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rintro _ (rfl | rfl)
    · exact ⟨Submodule.mem_comap.2 (by rw [h11]; exact Submodule.subset_span rfl),
        Submodule.mem_comap.2 (by rw [h12]; exact Submodule.zero_mem _)⟩
    · exact ⟨Submodule.mem_comap.2 (by rw [h21]; exact Submodule.zero_mem _),
        Submodule.mem_comap.2 (by rw [h22]; exact Submodule.subset_span rfl)⟩

end Submodule
