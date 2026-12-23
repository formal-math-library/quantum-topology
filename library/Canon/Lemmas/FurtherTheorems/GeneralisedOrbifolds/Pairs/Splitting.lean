/-
Systems of pairs with surgery: the first theory splits through the second.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Fillings

/-!
# The first theory splits through the second

In a system of pairs with surgery the spaces of the second theory are summands of those of the
first: there are natural projections, through which the first maps of all pairs factor.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData.exists_splitting`: the projections.
* `FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData.ext_cofilling`: the functionals of the
  bordisms to the empty surface separate the points of the second theory.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u u₁

namespace FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData

variable {k : Type v} [Field k] {B : Type u} [Category.{w} B] [MonoidalCategory B]
  {𝒮 : PairSystem.{w, v, u, u₁} k B} (𝒟 : 𝒮.SurgeryData) {M N : B}

/-- The two maps of a pair over the empty surface are one multiple of the identities. -/
theorem exists_eq_smul_id_of_total {p} (hp : p ∈ 𝒮.total 𝒟.o 𝒟.o) :
    ∃ c : k, p = (c • 𝟙 _, c • 𝟙 _) := by
  obtain ⟨q, hq, q', hq', h₁, h₂, -⟩ := 𝒟.exists_neck
  obtain ⟨c, hc⟩ := exists_eq_smul_of_finrank 𝒟.finrank_snd_o p.2
  have h := total_comp (hull_le_total _ _ _ hq) (hull_le_total _ _ _ hq')
  rw [h₁, h₂] at h
  have h0 := 𝒟.eq_zero _ (y := p.1 - c • 𝟙 _) (by
    convert Submodule.sub_mem _ hp (Submodule.smul_mem _ c h) using 1
    exact Prod.ext rfl (by simp [hc]))
  exact ⟨c, Prod.ext (sub_eq_zero.1 h0) hc⟩

/-- The spaces of the empty surface in both theories are isomorphic. -/
theorem nonempty_iso_o : Nonempty (𝒮.snd 𝒟.o ≅ 𝒮.fst 𝒟.o) := by
  have h : Module.finrank k (𝒮.fst 𝒟.o) = 1 := finrank_eq_one 𝒟.one 𝒟.one_ne_zero fun x =>
    (𝒟.exists_smul_one x).imp fun _ => Eq.symm
  have := Module.finite_of_finrank_eq_succ h
  have := Module.finite_of_finrank_eq_succ 𝒟.finrank_snd_o
  exact ⟨(LinearEquiv.ofFinrankEq _ _ (𝒟.finrank_snd_o.trans h.symm)).toModuleIso⟩

variable (τ : 𝒮.Tri (𝒟.S ⊗ 𝒟.S'))

include τ in
/-- The functionals of the bordisms to the empty surface separate the points of the space of a
surface in the second theory. -/
theorem ext_cofilling (a : 𝒮.Ob M) {V : ModuleCat.{v} k} {f g : V ⟶ 𝒮.snd a}
    (h : ∀ p ∈ 𝒮.total a 𝒟.o, f ≫ p.2 = g ≫ p.2) : f = g := by
  suffices ∀ x ∈ Submodule.span k
      {x | ∃ p ∈ 𝒮.total a 𝒟.o, ∃ q ∈ 𝒮.total 𝒟.o a, x = (p.1 ≫ q.1, p.2 ≫ q.2)},
      f ≫ x.2 = g ≫ x.2 by simpa using this _ (𝒟.collar_mem_span τ a)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, q, -, rfl⟩ := hx
    simp [reassoc_of% h p hp]
  | zero => simp
  | add x y _ _ hx hy => simp [Preadditive.comp_add, hx, hy]
  | smul c x _ hx => simp [hx]

variable (φ : 𝒮.snd 𝒟.o ≅ 𝒮.fst 𝒟.o)

include τ in
/-- **The projection at one surface.** -/
theorem exists_splitting_at (a : 𝒮.Ob M) :
    ∃ (proj : 𝒮.fst a ⟶ 𝒮.snd a) (incl : 𝒮.snd a ⟶ 𝒮.fst a), incl ≫ proj = 𝟙 _ ∧
      (∀ p ∈ 𝒮.total a 𝒟.o, proj ≫ p.2 ≫ φ.hom = p.1) ∧ proj ≫ incl = 𝒮.collar a := by
  let T : Submodule k ((𝒮.fst a ⟶ 𝒮.snd a) × (𝒮.snd a ⟶ 𝒮.fst a) ×
    (𝒮.fst a ⟶ 𝒮.fst a) × (𝒮.snd a ⟶ 𝒮.snd a)) := Submodule.span k
    {x | ∃ p ∈ 𝒮.total a 𝒟.o, ∃ q ∈ 𝒮.total 𝒟.o a,
      x = (p.1 ≫ φ.inv ≫ q.2, p.2 ≫ φ.hom ≫ q.1, p.1 ≫ q.1, p.2 ≫ q.2)}
  obtain ⟨proj, incl, hT⟩ : ∃ (proj : 𝒮.fst a ⟶ 𝒮.snd a) (incl : 𝒮.snd a ⟶ 𝒮.fst a),
      (proj, incl, 𝒮.collar a, 𝟙 (𝒮.snd a)) ∈ T := by
    have h : (𝒮.collar a, 𝟙 (𝒮.snd a)) ∈
        T.map ((LinearMap.snd k _ _).comp (LinearMap.snd k (𝒮.fst a ⟶ 𝒮.snd a) _)) := by
      rw [Submodule.map_span]
      refine Submodule.span_mono ?_ (𝒟.collar_mem_span τ a)
      rintro _ ⟨p, hp, q, hq, rfl⟩
      exact ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    obtain ⟨⟨f, g, x⟩, hx, rfl⟩ := h
    exact ⟨f, g, hx⟩
  have closed : ∀ q ∈ 𝒮.total 𝒟.o a, ∀ p ∈ 𝒮.total a 𝒟.o, ∃ c : k,
      q.1 ≫ p.1 = c • 𝟙 _ ∧ q.2 ≫ p.2 = c • 𝟙 _ := fun q hq p hp => by
    obtain ⟨c, hc⟩ := 𝒟.exists_eq_smul_id_of_total (total_comp hq hp)
    exact ⟨c, (Prod.ext_iff.1 hc).1, (Prod.ext_iff.1 hc).2⟩
  have h₁ : ∀ p ∈ 𝒮.total a 𝒟.o, proj ≫ p.2 ≫ φ.hom = p.1 := by
    intro p hp
    refine Eq.trans ?_ (collar_comp_total hp)
    suffices ∀ x ∈ T, x.1 ≫ p.2 ≫ φ.hom = x.2.2.1 ≫ p.1 from this _ hT
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p', hp', q, hq, rfl⟩ := hx
      obtain ⟨c, h, h'⟩ := closed q hq p hp
      simp [h, reassoc_of% h']
    | zero => simp
    | add x y _ _ hx hy => simp [Preadditive.add_comp, hx, hy]
    | smul c x _ hx => simp [hx]
  have h₂ : ∀ q ∈ 𝒮.total 𝒟.o a, φ.hom ≫ q.1 ≫ proj = q.2 := by
    intro q hq
    refine 𝒟.ext_cofilling τ a fun p hp => ?_
    obtain ⟨c, h, h'⟩ := closed q hq p hp
    have := h₁ p hp
    rw [← cancel_mono φ.hom]
    simp [this, h, h']
  refine ⟨proj, incl, ?_, h₁, ?_⟩
  · suffices ∀ x ∈ T, x.2.1 ≫ proj = x.2.2.2 from this _ hT
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hx
      simp [h₂ q hq]
    | zero => simp
    | add x y _ _ hx hy => simp [Preadditive.add_comp, hx, hy]
    | smul c x _ hx => simp [hx]
  · suffices ∀ x ∈ T, proj ≫ x.2.1 = x.2.2.1 from this _ hT
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hx
      simp [reassoc_of% (h₁ p hp)]
    | zero => simp
    | add x y _ _ hx hy => simp [Preadditive.comp_add, hx, hy]
    | smul c x _ hx => simp [hx]

include τ in
/-- **The first theory splits through the second**, by natural projections. -/
theorem exists_splitting : ∃ (proj : ∀ {M : B} (a : 𝒮.Ob M), 𝒮.fst a ⟶ 𝒮.snd a)
    (incl : ∀ {M : B} (a : 𝒮.Ob M), 𝒮.snd a ⟶ 𝒮.fst a),
    (∀ {M : B} (a : 𝒮.Ob M), incl a ≫ proj a = 𝟙 _) ∧
      (∀ {M : B} (a : 𝒮.Ob M), ∀ p ∈ 𝒮.total a 𝒟.o, proj a ≫ p.2 ≫ φ.hom = p.1) ∧
        ∀ {M N : B} (a : 𝒮.Ob M) (b : 𝒮.Ob N), ∀ p ∈ 𝒮.total a b,
          p.1 ≫ proj b = proj a ≫ p.2 ∧ proj a ≫ incl a ≫ p.1 = p.1 := by
  choose proj incl h₁ h₂ h₃ using fun x : Σ M : B, 𝒮.Ob M => 𝒟.exists_splitting_at τ φ x.2
  refine ⟨fun {M} a => proj ⟨M, a⟩, fun {M} a => incl ⟨M, a⟩, fun a => h₁ ⟨_, a⟩,
    fun a => h₂ ⟨_, a⟩, fun a b p hp => ⟨𝒟.ext_cofilling τ b fun q hq => ?_, ?_⟩⟩
  · rw [← cancel_mono φ.hom]
    simpa [h₂ ⟨_, b⟩ q hq] using (h₂ ⟨_, a⟩ _ (total_comp hp hq)).symm
  · rw [reassoc_of% (h₃ ⟨_, a⟩), collar_comp_total hp]

end FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData

end
