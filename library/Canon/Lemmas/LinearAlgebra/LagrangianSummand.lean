/-
Lagrangian submodules in the summands of an orthogonal decomposition.
-/
import Canon.Lemmas.LinearAlgebra.Lagrangian

/-!
# Lagrangian submodules in the summands of an orthogonal decomposition

A module with a bilinear form which is the orthogonal sum of two modules with forms has the
submodules `L₁ ⊕ L₂` with `L₁` and `L₂` Lagrangian in the two summands.  They are described here
inside the sum: they are the submodules which are the sum of their parts in the two summands,
the parts being Lagrangian for the restricted form.

## Main results

* `LinearMap.BilinForm.isLagrangianB_restrict_comap_iff`: the part of `L` in a submodule `H` is
  Lagrangian for the restricted form exactly when the form vanishes on `L ⊓ H` and every
  submodule of `H` which contains `L ⊓ H` and on which the form vanishes lies in `L`.
* `LinearMap.BilinForm.isLagrangianB_restrict_comap_iff_of_eq_top`: for `H = ⊤` this says that
  `L` is Lagrangian.
* `LinearMap.BilinForm.sup_inf_ker_and_isLagrangianB_restrict_iff`: for an orthogonal sum of two
  forms, given by two restriction maps, the submodules which are the sum of their parts in the
  two summands with Lagrangian parts are the submodules `L₁ ⊕ L₂` with `L₁` and `L₂` Lagrangian.
-/

namespace LinearMap.BilinForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The part of a submodule `L` in a submodule `H` is Lagrangian for the restriction of the form
to `H` exactly when the form vanishes on `L ⊓ H` and every submodule of `H` which contains
`L ⊓ H` and on which the form vanishes is contained in `L`. -/
theorem isLagrangianB_restrict_comap_iff (β : LinearMap.BilinForm R V) (H L : Submodule R V) :
    (β.restrict H).IsLagrangianB (L.comap H.subtype) ↔
      (∀ a ∈ L ⊓ H, ∀ b ∈ L ⊓ H, β a b = 0) ∧
        ∀ L' : Submodule R V, L' ≤ H → L ⊓ H ≤ L' → (∀ a ∈ L', ∀ b ∈ L', β a b = 0) →
          L' ≤ L := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha b hb => h1 ⟨a, ha.2⟩ ha.1 ⟨b, hb.2⟩ hb.1, fun L' hL'H hL' hiso a ha => ?_⟩
    exact h2 (L'.comap H.subtype) (fun x hx => hL' ⟨hx, x.2⟩)
      (fun x hx y hy => hiso x.1 hx y.1 hy) (show (⟨a, hL'H ha⟩ : H) ∈ L'.comap H.subtype from ha)
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha b hb => h1 a.1 ⟨ha, a.2⟩ b.1 ⟨hb, b.2⟩, fun L'' hL'' hiso x hx => ?_⟩
    refine h2 (L''.map H.subtype) ?_ ?_ ?_ (Submodule.mem_map_of_mem hx)
    · rintro _ ⟨y, -, rfl⟩
      exact y.2
    · intro a ha
      exact ⟨⟨a, ha.2⟩, hL'' (show (⟨a, ha.2⟩ : H) ∈ L.comap H.subtype from ha.1), rfl⟩
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      exact hiso y hy z hz

/-- For the whole module as the submodule `H`, the part of `L` in `H` is Lagrangian for the
restricted form exactly when `L` is Lagrangian. -/
theorem isLagrangianB_restrict_comap_iff_of_eq_top (β : LinearMap.BilinForm R V)
    {H : Submodule R V} (hH : H = ⊤) (L : Submodule R V) :
    (β.restrict H).IsLagrangianB (L.comap H.subtype) ↔ β.IsLagrangianB L := by
  rw [isLagrangianB_restrict_comap_iff]
  subst hH
  rw [inf_top_eq]
  exact ⟨fun h => ⟨h.1, fun L' hL hiso => h.2 L' le_top hL hiso⟩,
    fun h => ⟨h.1, fun L' _ hL hiso => h.2 L' hL hiso⟩⟩

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

/-- **Lagrangian submodules of an orthogonal sum, summand by summand.**  Let `V` be the direct
sum of `V₁` and `V₂` under the maps `f₁` and `f₂`, with the form `β` the orthogonal sum of the
forms `β₁` and `β₂`.  A submodule `L` is the sum of its parts in the two summands, the kernels of
`f₂` and of `f₁`, with both parts Lagrangian for the restricted form, exactly when it consists of
the vectors whose components lie in `L₁` and in `L₂`, for a Lagrangian submodule `L₁` of `V₁` and
a Lagrangian submodule `L₂` of `V₂`. -/
theorem sup_inf_ker_and_isLagrangianB_restrict_iff {β : LinearMap.BilinForm R V}
    {β₁ : LinearMap.BilinForm R V₁} {β₂ : LinearMap.BilinForm R V₂} {f₁ : V →ₗ[R] V₁}
    {f₂ : V →ₗ[R] V₂} (hinj : ∀ x, f₁ x = 0 → f₂ x = 0 → x = 0)
    (hsurj : ∀ a b, ∃ x, f₁ x = a ∧ f₂ x = b)
    (hβ : ∀ a b, β a b = β₁ (f₁ a) (f₁ b) + β₂ (f₂ a) (f₂ b)) (L : Submodule R V) :
    (L = L ⊓ LinearMap.ker f₂ ⊔ L ⊓ LinearMap.ker f₁ ∧
        (β.restrict (LinearMap.ker f₂)).IsLagrangianB (L.comap (LinearMap.ker f₂).subtype) ∧
        (β.restrict (LinearMap.ker f₁)).IsLagrangianB (L.comap (LinearMap.ker f₁).subtype)) ↔
      ∃ (L₁ : Submodule R V₁) (L₂ : Submodule R V₂), β₁.IsLagrangianB L₁ ∧ β₂.IsLagrangianB L₂ ∧
        L = L₁.comap f₁ ⊓ L₂.comap f₂ := by
  have heq : ∀ x u v, f₁ u = f₁ x → f₂ u = 0 → f₁ v = 0 → f₂ v = f₂ x → x = u + v := by
    intro x u v h1 h2 h3 h4
    refine sub_eq_zero.1 (hinj _ ?_ ?_)
    · rw [map_sub, map_add, h1, h3, add_zero, sub_self]
    · rw [map_sub, map_add, h2, h4, zero_add, sub_self]
  rw [isLagrangianB_restrict_comap_iff, isLagrangianB_restrict_comap_iff]
  constructor
  · rintro ⟨hsum, ⟨hi₁, hm₁⟩, ⟨hi₂, hm₂⟩⟩
    refine ⟨(L ⊓ LinearMap.ker f₂).map f₁, (L ⊓ LinearMap.ker f₁).map f₂, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have h := hi₁ a ha b hb
      rwa [hβ, LinearMap.mem_ker.1 ha.2, map_zero, LinearMap.zero_apply, add_zero] at h
    · intro L₁' hL₁' hiso y hy
      obtain ⟨x, hx1, hx2⟩ := hsurj y 0
      have hx : x ∈ L₁'.comap f₁ ⊓ LinearMap.ker f₂ :=
        ⟨show f₁ x ∈ L₁' by rw [hx1]; exact hy, LinearMap.mem_ker.2 hx2⟩
      have hxL : x ∈ L := by
        refine hm₁ (L₁'.comap f₁ ⊓ LinearMap.ker f₂) inf_le_right ?_ ?_ hx
        · intro a ha
          exact ⟨hL₁' (Submodule.mem_map_of_mem ha), ha.2⟩
        · intro a ha b hb
          rw [hβ, hiso _ ha.1 _ hb.1, LinearMap.mem_ker.1 ha.2, map_zero, LinearMap.zero_apply,
            add_zero]
      exact ⟨x, ⟨hxL, LinearMap.mem_ker.2 hx2⟩, hx1⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have h := hi₂ a ha b hb
      rwa [hβ, LinearMap.mem_ker.1 ha.2, map_zero, LinearMap.zero_apply, zero_add] at h
    · intro L₂' hL₂' hiso y hy
      obtain ⟨x, hx1, hx2⟩ := hsurj 0 y
      have hx : x ∈ L₂'.comap f₂ ⊓ LinearMap.ker f₁ :=
        ⟨show f₂ x ∈ L₂' by rw [hx2]; exact hy, LinearMap.mem_ker.2 hx1⟩
      have hxL : x ∈ L := by
        refine hm₂ (L₂'.comap f₂ ⊓ LinearMap.ker f₁) inf_le_right ?_ ?_ hx
        · intro a ha
          exact ⟨hL₂' (Submodule.mem_map_of_mem ha), ha.2⟩
        · intro a ha b hb
          rw [hβ, hiso _ ha.1 _ hb.1, LinearMap.mem_ker.1 ha.2, map_zero, LinearMap.zero_apply,
            zero_add]
      exact ⟨x, ⟨hxL, LinearMap.mem_ker.2 hx1⟩, hx2⟩
    · refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
      · rw [hsum] at hx
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
        refine ⟨?_, ?_⟩
        · show f₁ (u + v) ∈ (L ⊓ LinearMap.ker f₂).map f₁
          rw [map_add, LinearMap.mem_ker.1 hv.2, add_zero]
          exact Submodule.mem_map_of_mem hu
        · show f₂ (u + v) ∈ (L ⊓ LinearMap.ker f₁).map f₂
          rw [map_add, LinearMap.mem_ker.1 hu.2, zero_add]
          exact Submodule.mem_map_of_mem hv
      · obtain ⟨⟨u, hu, hu1⟩, ⟨v, hv, hv2⟩⟩ := hx
        rw [heq x u v hu1 (LinearMap.mem_ker.1 hu.2) (LinearMap.mem_ker.1 hv.2) hv2]
        exact L.add_mem hu.1 hv.1
  · rintro ⟨L₁, L₂, hL₁, hL₂, rfl⟩
    refine ⟨le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · obtain ⟨u, hu1, hu2⟩ := hsurj (f₁ x) 0
      obtain ⟨v, hv1, hv2⟩ := hsurj 0 (f₂ x)
      rw [heq x u v hu1 hu2 hv1 hv2]
      refine Submodule.add_mem_sup ⟨⟨?_, ?_⟩, LinearMap.mem_ker.2 hu2⟩
        ⟨⟨?_, ?_⟩, LinearMap.mem_ker.2 hv1⟩
      · show f₁ u ∈ L₁
        rw [hu1]
        exact hx.1
      · show f₂ u ∈ L₂
        rw [hu2]
        exact L₂.zero_mem
      · show f₁ v ∈ L₁
        rw [hv1]
        exact L₁.zero_mem
      · show f₂ v ∈ L₂
        rw [hv2]
        exact hx.2
    · intro a ha b hb
      rw [hβ, hL₁.1 _ ha.1.1 _ hb.1.1, LinearMap.mem_ker.1 ha.2, map_zero, LinearMap.zero_apply,
        add_zero]
    · intro L' hL'H hL' hiso a ha
      have ha2 : f₂ a = 0 := LinearMap.mem_ker.1 (hL'H ha)
      refine ⟨hL₁.2 (L'.map f₁) ?_ ?_ (Submodule.mem_map_of_mem ha), ?_⟩
      · intro y hy
        obtain ⟨x, hx1, hx2⟩ := hsurj y 0
        refine ⟨x, hL' ⟨⟨?_, ?_⟩, LinearMap.mem_ker.2 hx2⟩, hx1⟩
        · show f₁ x ∈ L₁
          rw [hx1]
          exact hy
        · show f₂ x ∈ L₂
          rw [hx2]
          exact L₂.zero_mem
      · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
        have h := hiso c hc d hd
        rwa [hβ, LinearMap.mem_ker.1 (hL'H hc), map_zero, LinearMap.zero_apply, add_zero] at h
      · show f₂ a ∈ L₂
        rw [ha2]
        exact L₂.zero_mem
    · intro a ha b hb
      rw [hβ, hL₂.1 _ ha.1.2 _ hb.1.2, LinearMap.mem_ker.1 ha.2, map_zero, LinearMap.zero_apply,
        zero_add]
    · intro L' hL'H hL' hiso a ha
      have ha1 : f₁ a = 0 := LinearMap.mem_ker.1 (hL'H ha)
      refine ⟨?_, hL₂.2 (L'.map f₂) ?_ ?_ (Submodule.mem_map_of_mem ha)⟩
      · show f₁ a ∈ L₁
        rw [ha1]
        exact L₁.zero_mem
      · intro y hy
        obtain ⟨x, hx1, hx2⟩ := hsurj 0 y
        refine ⟨x, hL' ⟨⟨?_, ?_⟩, LinearMap.mem_ker.2 hx1⟩, hx2⟩
        · show f₁ x ∈ L₁
          rw [hx1]
          exact L₁.zero_mem
        · show f₂ x ∈ L₂
          rw [hx2]
          exact hy
      · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
        have h := hiso c hc d hd
        rwa [hβ, LinearMap.mem_ker.1 (hL'H hc), map_zero, LinearMap.zero_apply, zero_add] at h

end LinearMap.BilinForm
