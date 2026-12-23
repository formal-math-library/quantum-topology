/-
The universal property of the integrable modules of an affine Lie algebra.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Irreducible

/-!
# The universal property of integrable modules

An integrable module of an affine Lie algebra maps to every module of the same level with a vector
of the same highest weight on which the lowering generators act nilpotently: the pair of the two
vectors generates an integrable submodule of the product, which is simple, so the graph of a map.

## Main results

* `LieAlgebra.exists_hom_of_graph`: simple submodules of a product are graphs.
* `LieAlgebra.AffineDatum.IsIntegrable.exists_hom`: the universal property.
* `LieAlgebra.AffineDatum.IsIntegrable.exists_equiv`: uniqueness.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

section General

variable {k L V W : Type*} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : L →ₗ⁅k⁆ Module.End k V) (π : L →ₗ⁅k⁆ Module.End k W)

/-- The submodule of a product of two representations that a vector generates. -/
theorem exists_cyclic_prod (v : V) (u : W) :
    ∃ (T : Submodule k (V × W)) (σ : L →ₗ⁅k⁆ Module.End k T) (t : T), t.1 = (v, u) ∧
      (∀ x s, (σ x s).1 = (ρ x s.1.1, π x s.1.2)) ∧
      ∀ S : Submodule k T, t ∈ S → (∀ x, ∀ s ∈ S, σ x s ∈ S) → S = ⊤ := by
  let T : Submodule k (V × W) :=
    sInf {S | (v, u) ∈ S ∧ ∀ x, ∀ s ∈ S, (ρ x).prodMap (π x) s ∈ S}
  have hT : ∀ x, ∀ s ∈ T, (ρ x).prodMap (π x) s ∈ T := fun x s hs =>
    Submodule.mem_sInf.2 fun S hS => hS.2 x s (Submodule.mem_sInf.1 hs S hS)
  refine ⟨T,
    { toFun := fun x => ((ρ x).prodMap (π x)).restrict (hT x)
      map_add' := fun x y => LinearMap.ext fun s => Subtype.ext (by simp)
      map_smul' := fun a x => LinearMap.ext fun s => Subtype.ext (by simp)
      map_lie' := fun {x y} => LinearMap.ext fun s => Subtype.ext (by
        simp [LieRing.of_associative_ring_bracket]) },
    ⟨(v, u), Submodule.mem_sInf.2 fun S hS => hS.1⟩, rfl, fun x s => rfl, fun S hS hstab => ?_⟩
  have hle : T ≤ S.map T.subtype := sInf_le ⟨⟨_, hS, rfl⟩, by
    rintro x _ ⟨s, hs, rfl⟩
    exact ⟨_, hstab x s hs, rfl⟩⟩
  refine eq_top_iff.2 fun s _ => ?_
  obtain ⟨z, hz, hzs⟩ := hle s.2
  rwa [← Subtype.ext hzs]

variable {ρ π}

/-- A simple submodule of a product which meets the second factor in zero and projects onto the
first is the graph of a map. -/
theorem exists_hom_of_graph {v : V} (hv : v ≠ 0)
    (hgen : ∀ S : Submodule k V, v ∈ S → (∀ x, ∀ y ∈ S, ρ x y ∈ S) → S = ⊤)
    {T : Submodule k (V × W)} {σ : L →ₗ⁅k⁆ Module.End k T} {t : T} (ht : t.1.1 = v)
    (hσ : ∀ x s, (σ x s).1 = (ρ x s.1.1, π x s.1.2))
    (hirr : ∀ S : Submodule k T, (∀ x, ∀ s ∈ S, σ x s ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ F : V →ₗ[k] W, F v = t.1.2 ∧ ∀ x y, F (ρ x y) = π x (F y) := by
  let p : T →ₗ[k] V := LinearMap.fst k V W ∘ₗ T.subtype
  have hp : ∀ x s, p (σ x s) = ρ x (p s) := fun x s => congrArg Prod.fst (hσ x s)
  have hinj : Function.Injective p := LinearMap.ker_eq_bot.1 <|
    (hirr (LinearMap.ker p) fun x s hs => by
      rw [LinearMap.mem_ker] at hs ⊢
      rw [hp, hs, map_zero]).resolve_right fun h => hv <| by
        rw [← ht]
        exact LinearMap.mem_ker.1 (h ▸ Submodule.mem_top : t ∈ LinearMap.ker p)
  have hsurj : Function.Surjective p := LinearMap.range_eq_top.1 <| hgen _ ⟨t, ht⟩ <| by
    rintro x _ ⟨s, rfl⟩
    exact ⟨σ x s, hp x s⟩
  let e := LinearEquiv.ofBijective p ⟨hinj, hsurj⟩
  have he : ∀ s, e.symm (p s) = s := e.symm_apply_apply
  refine ⟨LinearMap.snd k V W ∘ₗ T.subtype ∘ₗ e.symm.toLinearMap, ?_, fun x y => ?_⟩
  · rw [← ht]
    exact congrArg (fun s : T => s.1.2) (he t)
  · obtain ⟨s, rfl⟩ := hsurj y
    rw [← hp]
    change (e.symm (p (σ x s))).1.2 = π x (e.symm (p s)).1.2
    rw [he, he, hσ]

end General

namespace AffineDatum

open AffineLaurent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g] {D : AffineDatum ι g} {K : ℕ}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : D.LevelModule (K : ℂ) M} {w : ι → ℂ} {v : M}
  {N : Type*} [AddCommGroup N] [Module ℂ N]

/-- **The universal property of an integrable module.** -/
theorem IsIntegrable.exists_hom (h : D.IsIntegrable ρ w v) (π : D.LevelModule (K : ℂ) N) {u : N}
    (hu : D.IsHighest π w u) (hnil : ∀ o, ∃ k, (π.toLieHom (D.f o) ^ k) u = 0) :
    ∃ F : M →ₗ[ℂ] N, F v = u ∧ ∀ x m, F (ρ.toLieHom x m) = π.toLieHom x (F m) := by
  obtain ⟨T, σ, t, ht, hσ, hgen⟩ := exists_cyclic_prod ρ.toLieHom π.toLieHom v u
  have hpow : ∀ x n, (((σ x) ^ n) t).1 = ((ρ.toLieHom x ^ n) v, (π.toLieHom x ^ n) u) := by
    intro x n
    induction n with
    | zero => exact ht
    | succ n ih => simp only [pow_succ', Module.End.mul_apply, hσ, ih]
  let τ : D.LevelModule (K : ℂ) T := ⟨σ, LinearMap.ext fun s => Subtype.ext <| by
    rw [hσ, ρ.map_center, π.map_center]
    rfl⟩
  have hzero : ∀ x, ρ.toLieHom x v = 0 → π.toLieHom x u = 0 → σ x t = 0 := fun x h1 h2 =>
    Subtype.ext (by rw [hσ, ht, h1, h2]; rfl)
  have ht' : D.IsIntegrable τ w t :=
    { pos := fun c x hc => hzero _ (h.pos c x hc) (hu.pos c x hc)
      raise := fun i => hzero _ (h.raise i) (hu.raise i)
      weight := fun i => Subtype.ext <| by
        change (σ _ t).1 = w i • t.1
        rw [hσ, ht, h.weight, hu.weight]
        rfl
      ne_zero := fun h0 => h.ne_zero (congrArg Prod.fst (ht.symm.trans (congrArg Subtype.val h0)))
      gen := hgen
      nil := fun o => by
        obtain ⟨m, hm⟩ := h.nil o
        obtain ⟨n, hn⟩ := hnil o
        refine ⟨m + n, Subtype.ext ?_⟩
        change ((σ (D.f o) ^ (m + n)) t).1 = 0
        rw [hpow, pow_add (π.toLieHom _), Module.End.mul_apply, hn, map_zero, add_comm m, pow_add,
          Module.End.mul_apply, hm, map_zero]
        rfl }
  obtain ⟨F, hF, hF'⟩ := exists_hom_of_graph h.ne_zero h.gen (congrArg Prod.fst ht) hσ
    fun S hS => ht'.eq_bot_or_top hS
  exact ⟨F, by rw [hF, ht], hF'⟩

/-- An integrable module is determined by its highest weight. -/
theorem IsIntegrable.exists_equiv (h : D.IsIntegrable ρ w v) {π : D.LevelModule (K : ℂ) N} {u : N}
    (hu : D.IsIntegrable π w u) :
    ∃ F : M ≃ₗ[ℂ] N, F v = u ∧ ∀ x m, F (ρ.toLieHom x m) = π.toLieHom x (F m) := by
  obtain ⟨F, hF, hF'⟩ := h.exists_hom π hu.toIsHighest hu.nil
  refine ⟨LinearEquiv.ofBijective F ⟨LinearMap.ker_eq_bot.1 ?_, LinearMap.range_eq_top.1 ?_⟩,
    hF, hF'⟩
  · refine (h.eq_bot_or_top fun x m hm => ?_).resolve_right fun h0 => hu.ne_zero ?_
    · rw [LinearMap.mem_ker] at hm ⊢
      rw [hF', hm, map_zero]
    · rw [← hF]
      exact LinearMap.mem_ker.1 (h0 ▸ Submodule.mem_top)
  · refine hu.gen _ ⟨v, hF⟩ ?_
    rintro x _ ⟨m, rfl⟩
    exact ⟨_, hF' x m⟩

end AffineDatum

end LieAlgebra

end
