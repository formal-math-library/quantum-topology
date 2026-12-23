import Canon.Lemmas.FurtherNotions.FermionTwist.SignCover
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Parallel transport of twisted locally constant functions

Let `p : X → S` be a proper map whose fibres are connected locally.  Then the functions on the
fibres that are constant up to signs form a local system over `S`.

## Main results

* `FurtherNotions.SignSystem.exists_move`: the parallel transport.
-/

open Set Filter Topology TopologicalSpace

noncomputable section

namespace FurtherNotions

variable {X S : Type*} [TopologicalSpace X] {p : X → S}

theorem eventually_subtype_iff {q : X → Prop} {P : Subtype q → Prop} {x : Subtype q} :
    (∀ᶠ y in 𝓝 x, P y) ↔ ∀ᶠ y in 𝓝 x.1, ∀ hy, P ⟨y, hy⟩ := by
  rw [nhds_subtype_eq_comap, eventually_comap]
  exact eventually_congr (.of_forall fun y => ⟨fun h hy => h ⟨y, hy⟩ rfl,
    fun h a ha => by subst ha; exact h a.2⟩)

/-- The components of the fibres near a parameter can be numbered. -/
theorem _root_.FurtherTheory.IsFibrewiseConnected.exists_numbering [TopologicalSpace S] [T2Space X]
    (h : FurtherTheory.IsFibrewiseConnected p) (hp : IsProperMap p) (s : S) :
    ∃ (V : Opens S) (n : ℕ) (k : X → Fin (n + 1)), s ∈ V ∧ ∀ x, p x ∈ V →
      (∀ᶠ y in 𝓝 x, k y = k x) ∧ ∀ t ∈ V, IsConnected {y | p y = t ∧ k y = k x} := by
  classical
  obtain ⟨V, hs, n, κ, hκ⟩ := h.exists_locallyConstant hp s
  let k (x : X) : Fin (n + 1) := if hx : p x ∈ V then (κ ⟨x, hx⟩).castSucc else .last n
  have hk (x) (hx : p x ∈ V) : k x = (κ ⟨x, hx⟩).castSucc := dif_pos hx
  refine ⟨V, n, k, hs, fun x hx => ⟨?_, fun t ht => ?_⟩⟩
  · filter_upwards [eventually_subtype_iff.1 ((IsLocallyConstant.iff_eventually_eq _).1
      κ.isLocallyConstant ⟨x, hx⟩), hp.continuous.continuousAt.eventually (V.2.mem_nhds hx)]
      with y hy hyV
    rw [hk y hyV, hk x hx]
    exact congrArg _ (hy hyV)
  · convert (hκ t ht (κ ⟨x, hx⟩)).image _ continuous_subtype_val.continuousOn using 1
    ext y
    constructor
    · rintro ⟨rfl, hy⟩
      rw [hk y ht, hk x hx] at hy
      exact ⟨⟨y, ht⟩, ⟨rfl, Fin.castSucc_injective _ hy⟩, rfl⟩
    · rintro ⟨y, ⟨rfl, hy⟩, rfl⟩
      exact ⟨rfl, by rw [hk y.1 y.2, hk x hx, hy]⟩

namespace SignSystem

variable {τ : SignSystem X} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Functions on the fibres are constant up to signs near the fibre over `s` also in the direction
of the parameters. -/
def IsFlatAt (a : ∀ t, τ.spinors p E t) (s : S) : Prop :=
  ∀ x : {x // p x = s}, ∀ᶠ y in 𝓝 x.1, (a (p y)).1 ⟨y, rfl⟩ = τ.sign x.1 y • (a s).1 x

/-- Pullbacks of families that are constant up to signs have this property too. -/
theorem IsFlatAt.pull {X' S' : Type*} [TopologicalSpace X'] {τ' : SignSystem X'} {φ : X' → X}
    {σ : X' → ℤˣ} (h : IsMap τ' τ φ σ) {p' : X' → S'} {f : S' → S} (hp : ∀ x, p (φ x) = f (p' x))
    {a : ∀ t, τ.spinors p E t} {s : S'} (ha : IsFlatAt a (f s)) :
    IsFlatAt (fun t => h.pull hp t (a (f t))) s := fun x => by
  have key {z : X} {t : S} (e : p z = t) : (a t).1 ⟨z, e⟩ = (a (p z)).1 ⟨z, rfl⟩ := by
    subst e
    rfl
  have hx : p (φ x) = f s := (hp x).trans (congrArg f x.2)
  filter_upwards [h.1.continuousAt.eventually (ha ⟨φ x, hx⟩), h.2 x] with y h₁ h₂
  refine (congrArg (σ y • ·) ((key (hp y)).trans h₁)).trans ((smul_smul _ _ _).trans ?_)
  rw [h₂, ← smul_smul]
  rfl

/-- On a connected part of the covering of a fibre the lift of a function that is constant up to
signs is constant. -/
theorem sheet_smul_eq {t : S} (g : τ.spinors p E t) {C : Set (Cover τ)} (hC : IsPreconnected C)
    (hCt : ∀ b ∈ C, p b.point = t) {b c : Cover τ} (hb : b ∈ C) (hc : c ∈ C) :
    b.sheet • g.1 ⟨b.point, hCt b hb⟩ = c.sheet • g.1 ⟨c.point, hCt c hc⟩ := by
  let u (b : C) : E := b.1.sheet • g.1 ⟨b.1.point, hCt b b.2⟩
  have hu : IsLocallyConstant u := (IsLocallyConstant.iff_eventually_eq u).2 fun b => by
    have h₁ := eventually_subtype_iff.1 (g.2 ⟨b.1.point, hCt b b.2⟩)
    exact eventually_subtype_iff.2 (Cover.eventually_nhds.2 (h₁.mono fun y hy hc =>
      (congrArg ((b.1.sheet * τ.sign b.1.point y) • ·) (hy (hCt _ hc))).trans
        ((smul_smul _ _ _).trans (congrArg (· • _)
          (by rw [mul_assoc, Int.units_mul_self, mul_one])))))
  have := isPreconnected_iff_preconnectedSpace.1 hC
  exact hu.apply_eq_of_preconnectedSpace ⟨b, hb⟩ ⟨c, hc⟩

variable [TopologicalSpace S]

/-- Families of functions that are constant up to signs and agree on a fibre agree on the fibres
near it. -/
theorem IsFlatAt.eventually_eq {a b : ∀ t, τ.spinors p E t} {s : S} (hp : IsClosedMap p)
    (ha : IsFlatAt a s) (hb : IsFlatAt b s) (h : a s = b s) : ∀ᶠ t in 𝓝 s, a t = b t := by
  filter_upwards [hp.eventually_nhds_fiber s (p := fun y => (a (p y)).1 ⟨y, rfl⟩ =
    (b (p y)).1 ⟨y, rfl⟩) fun x hx => by
      filter_upwards [ha ⟨x, hx⟩, hb ⟨x, hx⟩] with y h₁ h₂
      rw [h₁, h₂, h]] with t ht
  refine Subtype.ext (funext ?_)
  rintro ⟨x, rfl⟩
  exact ht x rfl

/-- The same for families that depend linearly on elements of a space of finite dimension. -/
theorem IsFlatAt.eventually_linearMap_eq {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] {a b : ∀ t, M →ₗ[ℝ] τ.spinors p E t} {s : S} (hp : IsClosedMap p)
    (ha : ∀ m, IsFlatAt (fun t => a t m) s) (hb : ∀ m, IsFlatAt (fun t => b t m) s)
    (h : a s = b s) : ∀ᶠ t in 𝓝 s, a t = b t := by
  obtain ⟨n, m, hm⟩ := Module.Finite.exists_fin (R := ℝ) (M := M)
  filter_upwards [eventually_all.2 fun i => (ha (m i)).eventually_eq hp (hb (m i))
    (LinearMap.congr_fun h _)] with t ht
  exact LinearMap.ext_on_range hm ht

variable [T2Space X] (h : FurtherTheory.IsFibrewiseConnected p) (hp : IsProperMap p)

include h hp

/-- The components of the fibres of the covering near a parameter can be numbered in such a way that
the numbers of the components on the other sheet depend on them. -/
theorem exists_numbering (τ : SignSystem X) (s : S) :
    ∃ (V : Opens S) (n : ℕ) (k : Cover τ → Fin (n + 1)), s ∈ V ∧
      (∀ a, p a.point ∈ V → (∀ᶠ b in 𝓝 a, k b = k a) ∧
        ∀ t ∈ V, IsConnected {b | p b.point = t ∧ k b = k a}) ∧
      ∀ a b, p a.point ∈ V → p b.point ∈ V → k a = k b → k (-a) = k (-b) := by
  have hp' := hp.comp (Cover.isProperMap_point (τ := τ))
  obtain ⟨V, n, k, hs, hk⟩ := (Cover.isFibrewiseConnected h).exists_numbering hp' s
  have hV {a : Cover τ} (ha : p a.point = s) : p a.point ∈ V := ha.symm ▸ hs
  have key (a) (ha : p a.point = s) :
      ∀ᶠ b in 𝓝 a, ∀ c, p c.point = s → k c = k b → k (-c) = k (-b) := by
    have hn (b) (hb : p b.point = s) : ∀ᶠ c in 𝓝 b, k (-c) = k (-b) :=
      (Cover.continuous_neg.tendsto b).eventually (hk (-b) (hV hb)).1
    filter_upwards [(hk a (hV ha)).1, hn a ha] with b hb hb' c hcs hcb
    refine Eq.trans ?_ hb'.symm
    refine ((hk a (hV ha)).2 s hs).isPreconnected.induction₂' (fun c b => k (-c) = k (-b))
      (fun c hc => ?_) (fun _ _ _ _ _ _ => Eq.trans) ⟨hcs, hcb.trans hb⟩ ⟨ha, rfl⟩
    exact nhdsWithin_le_nhds ((hn c hc.1).mono fun _ h => ⟨h.symm, h⟩)
  obtain ⟨W, hW, hWo, hsW⟩ := eventually_nhds_iff.1 (hp'.isClosedMap.eventually_nhds_fiber s key)
  refine ⟨V ⊓ ⟨W, hWo⟩, n, k, ⟨hs, hsW⟩, fun a ha => ⟨(hk a ha.1).1, fun t ht =>
    (hk a ha.1).2 t ht.1⟩, fun a b ha hb hab => ?_⟩
  obtain ⟨c, hcs, hca⟩ := ((hk a ha.1).2 s hs).nonempty
  exact (hW _ ha.2 a rfl c hcs hca).symm.trans (hW _ hb.2 b rfl c hcs (hca.trans hab))

/-- The functions on the fibres near a parameter that are constant up to signs are the restrictions
of those of a space of finite dimension. -/
theorem exists_extensions [FiniteDimensional ℝ E] (τ : SignSystem X) (s : S) :
    ∃ (V : Opens S) (A : Submodule ℝ (X → E)), s ∈ V ∧ FiniteDimensional ℝ A ∧
      (∀ f ∈ A, ∀ x, (p x ∈ V → ∀ᶠ y in 𝓝 x, f y = τ.sign x y • f x) ∧ (p x ∉ V → f x = 0)) ∧
      ∀ t ∈ V, ∀ g : τ.spinors p E t, ∃! f, f ∈ A ∧ ∀ x : {x // p x = t}, f x = g.1 x := by
  obtain ⟨V, n, k, hs, hk, hk'⟩ := exists_numbering h hp τ s
  let A : Submodule ℝ (X → E) := {
    carrier := {f | (∀ x, p x ∉ V → f x = 0) ∧ ∀ a b : Cover τ, p a.point ∈ V →
      p b.point ∈ V → k a = k b → a.sheet • f a.point = b.sheet • f b.point}
    zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ _ => (smul_zero _).trans (smul_zero _).symm⟩
    add_mem' := fun {f g} hf hg => ⟨fun x hx => by
      rw [Pi.add_apply, hf.1 x hx, hg.1 x hx, add_zero], fun a b ha hb hab => by
        rw [Pi.add_apply, Pi.add_apply, smul_add, smul_add, hf.2 a b ha hb hab, hg.2 a b ha hb hab]⟩
    smul_mem' := fun c f hf => ⟨fun x hx => by rw [Pi.smul_apply, hf.1 x hx, smul_zero],
      fun a b ha hb hab => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_comm, hf.2 a b ha hb hab, smul_comm]⟩ }
  refine ⟨V, A, hs, ?_, fun f hf x => ⟨fun hx => ?_, hf.1 x⟩, fun t ht g => ?_⟩
  · classical
    let L : (Fin (n + 1) → E) →ₗ[ℝ] X → E :=
      LinearMap.pi fun x => if p x ∈ V then LinearMap.proj (k ⟨x, 1⟩) else 0
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range L) fun f hf => ?_
    refine ⟨Function.extend (fun x : {x // p x ∈ V} => k ⟨x, 1⟩) (fun x => f x) 0,
      funext fun x => ?_⟩
    by_cases hx : p x ∈ V
    · have he : Function.FactorsThrough (fun x : {x // p x ∈ V} => f x) fun x => k ⟨x, 1⟩ :=
        fun x y e => by simpa using hf.2 ⟨x, 1⟩ ⟨y, 1⟩ x.2 y.2 e
      simpa [L, hx] using he.extend_apply 0 ⟨x, hx⟩
    · simp [L, hx, hf.1 x hx]
  · filter_upwards [Cover.eventually_nhds.1 (hk ⟨x, 1⟩ hx).1,
      hp.continuous.continuousAt.eventually (V.2.mem_nhds hx)] with y hy hyV
    have e := hf.2 (Cover.near ⟨x, 1⟩ y) ⟨x, 1⟩ hyV hx hy
    simp only [Cover.near, one_mul, one_smul] at e
    rw [← e, smul_smul, Int.units_mul_self, one_smul]
  · have hv (x : X) : ∃ v : E, (p x ∉ V → v = 0) ∧ ∀ b : Cover τ, ∀ hb : p b.point = t,
        p x ∈ V → k b = k ⟨x, 1⟩ → b.sheet • g.1 ⟨b.point, hb⟩ = v := by
      by_cases hx : p x ∈ V
      · obtain ⟨b, hb⟩ := ((hk ⟨x, 1⟩ hx).2 t ht).nonempty
        exact ⟨_, fun h => (h hx).elim, fun c hc _ hcx => sheet_smul_eq g
          ((hk ⟨x, 1⟩ hx).2 t ht).isPreconnected (fun _ h => h.1) ⟨hc, hcx⟩ hb⟩
      · exact ⟨0, fun _ => rfl, fun _ _ h => (hx h).elim⟩
    choose f hf₀ hf using hv
    have hf' (a b : Cover τ) (ha : p a.point ∈ V) (hb : p b.point = t) (hab : k b = k a) :
        b.sheet • g.1 ⟨b.point, hb⟩ = a.sheet • f a.point := by
      obtain ⟨x, ε⟩ := a
      obtain rfl | rfl := Int.units_eq_one_or ε
      · exact (hf x b hb ha hab).trans (one_smul _ _).symm
      · have e := hf x (-b) hb ha (hk' b _ (hb.symm ▸ ht) ha hab)
        rw [← e, smul_smul]
        exact congrArg (· • _) (by simp [Cover.sheet_neg])
    refine ⟨f, ⟨⟨hf₀, fun a b ha hb hab => ?_⟩, fun x => ?_⟩, fun f' ⟨hA, hg'⟩ => ?_⟩
    · obtain ⟨c, hc, hca⟩ := ((hk a ha).2 t ht).nonempty
      exact (hf' a c ha hc hca).symm.trans (hf' b c hb hc (hca.trans hab))
    · simpa using (hf' ⟨x, 1⟩ ⟨x, 1⟩ (x.2.symm ▸ ht) x.2 rfl).symm
    · funext x
      by_cases hx : p x ∈ V
      · obtain ⟨c, hc, hcx⟩ := ((hk ⟨x, 1⟩ hx).2 t ht).nonempty
        rw [← hf x c hc hx hcx, ← hg' ⟨_, hc⟩]
        exact (one_smul _ _).symm.trans (hA.2 ⟨x, 1⟩ c hx (hc.symm ▸ ht) hcx.symm)
      · rw [hA.1 x hx, hf₀ x hx]

/-- The parallel transport of functions that are constant up to signs to the fibres near a fibre,
and the finite dimension of the space of these functions. -/
theorem exists_finiteDimensional_move [FiniteDimensional ℝ E] (τ : SignSystem X) (s : S) :
    FiniteDimensional ℝ (τ.spinors p E s) ∧
      ∃ move : ∀ t, τ.spinors p E s →ₗ[ℝ] τ.spinors p E t, move s = LinearMap.id ∧
        ∀ᶠ t in 𝓝 s, Function.Bijective (move t) ∧ ∀ a, IsFlatAt (fun t => move t a) t := by
  obtain ⟨V, A, hs, _, hA, hA'⟩ := exists_extensions (E := E) h hp τ s
  have hr (t) (f : A) : LinearMap.funLeft ℝ E Subtype.val f.1 ∈ τ.spinors p E t := fun x =>
    eventually_subtype_iff.2 <| by
      by_cases ht : p x ∈ V
      · exact ((hA f.1 f.2 x).1 ht).mono fun _ h _ => h
      · refine .of_forall fun y hy => ((hA f.1 f.2 y).2 ?_).trans ?_
        · rwa [hy.trans x.2.symm]
        · exact ((congrArg _ ((hA f.1 f.2 x).2 ht)).trans (smul_zero _)).symm
  let R (t) : A →ₗ[ℝ] τ.spinors p E t :=
    ((LinearMap.funLeft ℝ E Subtype.val).comp A.subtype).codRestrict _ (hr t)
  have hR (t) (ht : t ∈ V) : Function.Bijective (R t) := by
    refine (Function.bijective_iff_existsUnique _).2 fun g => ?_
    obtain ⟨f, ⟨hf, hfg⟩, hu⟩ := hA' t ht g
    exact ⟨⟨f, hf⟩, Subtype.ext (funext hfg), fun f' e => Subtype.ext (hu f'.1
      ⟨f'.2, fun x => congrFun (congrArg Subtype.val e) x⟩)⟩
  let e := LinearEquiv.ofBijective (R s) (hR s hs)
  refine ⟨.of_surjective (R s) (hR s hs).2, fun t => (R t).comp e.symm.toLinearMap,
    LinearMap.ext e.apply_symm_apply, ?_⟩
  filter_upwards [V.2.mem_nhds hs] with t ht
  exact ⟨(hR t ht).comp e.symm.bijective, fun f x => (hA _ (e.symm f).2 x).1 (x.2.symm ▸ ht)⟩

theorem finiteDimensional_spinors [FiniteDimensional ℝ E] (τ : SignSystem X) (s : S) :
    FiniteDimensional ℝ (τ.spinors p E s) :=
  (exists_finiteDimensional_move h hp τ s).1

/-- The functions on the fibres that are constant up to signs form a local system. -/
theorem exists_move [FiniteDimensional ℝ E] (τ : SignSystem X) :
    ∃ move : ∀ s t, τ.spinors p E s →ₗ[ℝ] τ.spinors p E t, (∀ s, move s s = LinearMap.id) ∧
      ∀ s, ∀ᶠ t in 𝓝 s, Function.Bijective (move s t) ∧ (∀ a, IsFlatAt (fun t => move s t a) t) ∧
        ∀ᶠ r in 𝓝 t, move t r ∘ₗ move s t = move s r := by
  choose _ move hm hm' using exists_finiteDimensional_move (E := E) h hp τ
  refine ⟨move, hm, fun s => (hm' s).mono fun t ht => ⟨ht.1, ht.2, ?_⟩⟩
  refine IsFlatAt.eventually_linearMap_eq hp.isClosedMap (fun a => ?_) ht.2 ?_
  · exact (hm' t).self_of_nhds.2 _
  · rw [hm t, LinearMap.id_comp]

end SignSystem

end FurtherNotions

end
