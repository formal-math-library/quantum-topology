import Canon.Lemmas.LanglandsStatement.RankedDeterminant
import Canon.Lemmas.LanglandsSpectral.HK.Lattice.RankVolume
import Canon.Lemmas.LanglandsStatement.Hecke.BandIdeal

/-!
# Stages of two lattices with one volume

Let two modules with volume forms map to one module off a band divisor, compatibly with a volume
form there.  The pairs with one image whose first member is a multiple by a large power of the
ideal are stages of the relative determinant, below every stage, and either member of a pair with
one image determines the other.

## Main definitions

* `LanglandsSpectral.IsVolumeForm ω`: volumes generate the unit ideal and satisfy Cramer's rule.
* `LanglandsSpectral.IsLatticeMap`: a map to the sections off the divisor respecting volumes.
* `LanglandsSpectral.powerStage`: the pairs with first member in a power of the ideal.

## Main results

* `LanglandsSpectral.IsVolumeForm.finite_projective`
* `LanglandsSpectral.exists_forall_isStage_powerStage`
* `LanglandsSpectral.exists_powerStage_le`
-/

noncomputable section

universe u

open Module LanglandsStatement LanglandsStatement.RankedDet
open BeilinsonDrinfeldGrassmannian (IsBandIdeal)

namespace LanglandsSpectral

variable {S N N₁ : Type u} [CommRing S] [AddCommGroup N] [Module S N] [AddCommGroup N₁]
  [Module S N₁] {n : ℕ}

/-- An alternating form of top degree: its values generate the unit ideal and it satisfies
Cramer's rule. -/
structure IsVolumeForm (ω : N [⋀^Fin n]→ₗ[S] S) : Prop where
  volumeIdeal_top : volumeIdeal ω ⊤ = ⊤
  smul_mem_span : ∀ v w, ω v • w ∈ Submodule.span S (Set.range v)

namespace IsVolumeForm

variable {ω : N [⋀^Fin n]→ₗ[S] S} (hω : IsVolumeForm ω)
include hω

/-- Cramer's rule with its coefficients, after one more factor of the volume. -/
theorem sq_smul_eq_sum (v : Fin n → N) (w : N) :
    (ω v * ω v) • w = ∑ l, (ω v * ω (Function.update v l w)) • v l := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 (hω.smul_mem_span v w)
  have key : ∀ l, ω v * ω (Function.update v l w) = c l * ω v := fun l => by
    rw [← smul_eq_mul, ← ω.map_update_smul, ← hc, ω.map_update_sum, Finset.sum_eq_single l]
    · rw [ω.map_update_smul, Function.update_eq_self, smul_eq_mul]
    · intro j _ hj
      rw [ω.map_update_smul, ω.map_update_self _ hj.symm, smul_zero]
    · simp
  simp only [key]
  rw [mul_smul, ← hc, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]

/-- A module with a volume form is finite projective. -/
theorem finite_projective : Module.Finite S N ∧ Module.Projective S N := by
  classical
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (α := Fin n → N)
    (v := fun v => ω v * ω v)).1 (show (1 : S) ∈ Ideal.span (Set.range fun v => ω v * ω v) from by
      rw [← Ideal.eq_top_iff_one]
      have h := Ideal.span_pow_eq_top _ ((congrArg Ideal.span (?_ : Set.range ω = _)).trans
        hω.volumeIdeal_top) 2
      · rwa [← Set.range_comp, show (fun x => x ^ 2) ∘ (ω : (Fin n → N) → S) =
          fun v => ω v * ω v from funext fun v => pow_two _] at h
      · ext a; simp)
  let α : N →ₗ[S] (c.support × Fin n → S) := LinearMap.pi fun p =>
    (c p.1.1 * ω p.1.1) • ω.toMultilinearMap.toLinearMap p.1.1 p.2
  let β : (c.support × Fin n → S) →ₗ[S] N :=
    Fintype.linearCombination S fun p => p.1.1 p.2
  have hβα : β ∘ₗ α = LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, Fintype.linearCombination_apply,
      Fintype.sum_prod_type]
    conv_rhs => rw [← one_smul S w, ← hc, Finsupp.sum, Finset.sum_smul,
      ← Finset.sum_coe_sort c.support]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul, mul_smul, hω.sq_smul_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]
    show ((c v.1 * ω v.1) • ω (Function.update v.1 l w)) • v.1 l = _
    rw [smul_eq_mul, mul_assoc]
  exact ⟨Module.Finite.of_surjective β fun w => ⟨α w, LinearMap.congr_fun hβα w⟩,
    Module.Projective.of_split α β hβα⟩

/-- The volumes of the tuples of multiples by an ideal generate the power of it. -/
theorem volumeIdeal_smul_top (J : Ideal S) : volumeIdeal ω (J • ⊤) = J ^ n := by
  classical
  refine le_antisymm (Ideal.span_le.2 ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    suffices ∀ m ≤ n, ∀ u : Fin n → N, (∀ i : Fin n, i.1 < m → u i ∈ J • (⊤ : Submodule S N)) →
        ω u ∈ J ^ m from this n le_rfl v fun i _ => hv i
    intro m
    induction m with
    | zero => intro _ u _; simp
    | succ m ih =>
      intro hm u hu
      suffices ∀ y ∈ J • (⊤ : Submodule S N), ω (Function.update u ⟨m, hm⟩ y) ∈ J ^ (m + 1) by
        simpa using this _ (hu ⟨m, hm⟩ m.lt_succ_self)
      intro y hy
      refine Submodule.smul_induction_on hy (fun t ht z _ => ?_) fun y z hy hz => ?_
      · rw [ω.map_update_smul, smul_eq_mul, pow_succ']
        refine Ideal.mul_mem_mul ht (ih (Nat.le_of_succ_le hm) _ fun i hi => ?_)
        rw [Function.update_of_ne (fun h => hi.ne (congrArg Fin.val h))]
        exact hu i (hi.trans m.lt_succ_self)
      · rw [ω.map_update_add]
        exact add_mem hy hz
  · intro a ha
    suffices ∀ x ∈ volumeIdeal ω ⊤, a * x ∈ volumeIdeal ω (J • ⊤) by
      simpa using this 1 (hω.volumeIdeal_top.ge trivial)
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, -, rfl⟩ := hx
      suffices ∀ m ≤ n, ∀ a ∈ J ^ m, ∀ v : Fin n → N,
          (∀ i : Fin n, m ≤ i.1 → v i ∈ J • (⊤ : Submodule S N)) →
            a * ω v ∈ volumeIdeal ω (J • ⊤) from this n le_rfl a ha v fun i hi =>
        absurd i.2 (not_lt.2 hi)
      intro m
      induction m with
      | zero =>
        intro _ a _ v hv
        exact Ideal.mul_mem_left _ a (apply_mem_volumeIdeal ω fun i => hv i (Nat.zero_le _))
      | succ m ih =>
        intro hm a ha v hv
        rw [pow_succ] at ha
        refine Submodule.mul_induction_on ha (fun b hb t ht => ?_) fun b c hb hc => ?_
        · rw [mul_assoc, ← smul_eq_mul t, ← Function.update_eq_self ⟨m, hm⟩ v,
            ← ω.map_update_smul]
          refine ih (Nat.le_of_succ_le hm) b hb _ fun i hi => ?_
          rcases eq_or_ne i ⟨m, hm⟩ with rfl | hne
          · rw [Function.update_self]
            exact Submodule.smul_mem_smul ht trivial
          · rw [Function.update_of_ne hne]
            exact hv i (lt_of_le_of_ne hi fun h => hne (Fin.ext h.symm))
        · rw [add_mul]
          exact add_mem hb hc
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ c hx

end IsVolumeForm

variable {K M : Type u} [CommRing K] [Algebra S K] [AddCommGroup M] [Module K M]

/-- A semilinear map to a module with a volume form off the divisor that respects volumes. -/
structure IsLatticeMap (ω : N [⋀^Fin n]→ₗ[S] S) (ωK : M [⋀^Fin n]→ₗ[K] K)
    (r : N →ₛₗ[algebraMap S K] M) : Prop where
  isVolumeForm : IsVolumeForm ω
  smul_mem_span : ∀ v w, ωK v • w ∈ Submodule.span K (Set.range v)
  volume_eq : ∀ v, ωK (fun i => r (v i)) = algebraMap S K (ω v)

variable {R : Type u} [CommRing R] [Algebra R S] {I : Ideal S}
  {ω : N [⋀^Fin n]→ₗ[S] S} {ω₁ : N₁ [⋀^Fin n]→ₗ[S] S} {ωK : M [⋀^Fin n]→ₗ[K] K}
  {r : N →ₛₗ[algebraMap S K] M} {r₁ : N₁ →ₛₗ[algebraMap S K] M}

namespace IsLatticeMap

variable (hr : IsLatticeMap ω ωK r) (hinj : Function.Injective (algebraMap S K))
include hr

include hinj in
/-- A lattice map is injective. -/
theorem injective : Function.Injective r := by
  classical
  rw [injective_iff_map_eq_zero]
  intro w hw
  suffices ∀ x ∈ volumeIdeal ω ⊤, ∀ y ∈ volumeIdeal ω ⊤, (x * y) • w = 0 by
    simpa using this 1 (hr.isVolumeForm.volumeIdeal_top.ge trivial) 1
      (hr.isVolumeForm.volumeIdeal_top.ge trivial)
  have hv : ∀ v, (ω v * ω v) • w = 0 := fun v => by
    rw [hr.isVolumeForm.sq_smul_eq_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hinj (show algebraMap S K (ω (Function.update v l w)) = algebraMap S K 0 from ?_),
      mul_zero, zero_smul]
    rw [map_zero, ← hr.volume_eq]
    refine ωK.map_coord_zero (i := l) ?_
    rw [Function.update_self, hw]
  intro x hx y hy
  let 𝔞 : Ideal S := (LinearMap.toSpanSingleton S N w).ker
  have hrad : volumeIdeal ω ⊤ ≤ 𝔞.radical := Ideal.span_le.2 fun _ ⟨v, _, e⟩ =>
    ⟨2, by show (_ ^ 2 : S) • w = 0; rw [pow_two, ← e]; exact hv v⟩
  have htop : 𝔞 = ⊤ := Ideal.radical_eq_top.1 (top_le_iff.1
    (hr.isVolumeForm.volumeIdeal_top.ge.trans hrad))
  exact htop.ge (Submodule.mem_top (x := x * y))

/-- The image of a lattice spans. -/
theorem span_range_eq_top : Submodule.span K (Set.range r) = ⊤ := by
  refine top_unique fun x _ => ?_
  let 𝔞 : Ideal K := (Submodule.span K (Set.range r)).comap (LinearMap.toSpanSingleton K M x)
  have h : (volumeIdeal ω ⊤).map (algebraMap S K) ≤ 𝔞 := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨v, -, rfl⟩
    show algebraMap S K (ω v) • x ∈ Submodule.span K (Set.range r)
    rw [← hr.volume_eq]
    exact Submodule.span_mono (Set.range_comp_subset_range v r) (hr.smul_mem_span _ x)
  rw [hr.isVolumeForm.volumeIdeal_top, Ideal.map_top] at h
  simpa [𝔞] using h (Submodule.mem_top (x := (1 : K)))

variable (hI : IsBandIdeal R K I)
include hI

/-- Poles of sections off the divisor are bounded against a lattice. -/
theorem exists_pow_smul_mem_range (x : M) :
    ∃ e, ∀ t ∈ I ^ e, ∃ v, r v = algebraMap S K t • x := by
  induction (hr.span_range_eq_top.ge (Submodule.mem_top (x := x))) using
    Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact ⟨0, fun t _ => ⟨t • v, r.map_smulₛₗ t v⟩⟩
  | zero => exact ⟨0, fun t _ => ⟨0, by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨e', he'⟩ := hy
    refine ⟨max e e', fun t ht => ?_⟩
    obtain ⟨v, hv⟩ := he t (Ideal.pow_le_pow_right (le_max_left _ _) ht)
    obtain ⟨v', hv'⟩ := he' t (Ideal.pow_le_pow_right (le_max_right _ _) ht)
    exact ⟨v + v', by rw [map_add, hv, hv', smul_add]⟩
  | smul c x _ hx =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨e', he'⟩ := hI.exists_pow_mul_mem c
    refine ⟨e + e', fun t ht => ?_⟩
    rw [pow_add] at ht
    refine Submodule.mul_induction_on ht (fun a ha b hb => ?_) fun a b ha hb => ?_
    · obtain ⟨v, hv⟩ := he a ha
      obtain ⟨d, hd⟩ := he' b hb
      exact ⟨d • v, by rw [r.map_smulₛₗ, hv, hd, smul_smul, smul_smul, map_mul]; ring_nf⟩
    · obtain ⟨v, hv⟩ := ha
      obtain ⟨v', hv'⟩ := hb
      exact ⟨v + v', by rw [map_add, map_add, hv, hv', add_smul]⟩

variable (hr₁ : IsLatticeMap ω₁ ωK r₁)
include hr₁

/-- A power of the ideal takes one lattice into the other. -/
theorem exists_bound : ∃ e, ∀ w ∈ I ^ e • (⊤ : Submodule S N₁), ∃ v, r v = r₁ w := by
  classical
  obtain ⟨G, hG⟩ := hr₁.isVolumeForm.finite_projective.1.fg_top
  choose e he using fun g : N₁ => hr.exists_pow_smul_mem_range hI (r₁ g)
  refine ⟨G.sup e, fun w hw => Submodule.smul_induction_on hw (fun t ht z hzt => ?_)
    fun y z ⟨v, hv⟩ ⟨v', hv'⟩ => ⟨v + v', by rw [map_add, map_add, hv, hv']⟩⟩
  clear hzt
  induction (hG.symm ▸ Submodule.mem_top : z ∈ Submodule.span S (G : Set N₁)) using
    Submodule.span_induction with
  | mem g hg =>
    obtain ⟨v, hv⟩ := he g t (Ideal.pow_le_pow_right (Finset.le_sup hg) ht)
    exact ⟨v, by rw [hv, r₁.map_smulₛₗ]⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨v, hv⟩ := hy
    obtain ⟨v', hv'⟩ := hz
    exact ⟨v + v', by rw [smul_add, map_add, map_add, hv, hv']⟩
  | smul c y _ hy =>
    obtain ⟨v, hv⟩ := hy
    exact ⟨c • v, by rw [r.map_smulₛₗ, hv, smul_comm t c y, r₁.map_smulₛₗ c]⟩

end IsLatticeMap

/-- The agreeing pairs with first member a multiple by a power of the ideal. -/
def powerStage (I : Ideal S) (Γ : Submodule S (N × N₁)) (e : ℕ) : Submodule S (N × N₁) :=
  Γ ⊓ (I ^ e • (⊤ : Submodule S N)).comap (LinearMap.fst S N N₁)

variable {Γ : Submodule S (N × N₁)} (hΓ : ∀ p, p ∈ Γ ↔ r p.1 = r₁ p.2)
  (hr : IsLatticeMap ω ωK r) (hr₁ : IsLatticeMap ω₁ ωK r₁) (hI : IsBandIdeal R K I)
include hΓ hr hr₁ hI

omit hr₁ in
/-- An agreeing pair is determined by its second member. -/
theorem eq_zero_of_snd_eq_zero (p : N × N₁) (hp : p ∈ Γ) (h : p.2 = 0) : p = 0 := by
  refine Prod.ext ((hr.injective hI.injective) ?_) h
  rw [(hΓ p).1 hp, h, map_zero, Prod.fst_zero, map_zero]

omit hr in
/-- An agreeing pair is determined by its first member. -/
theorem eq_zero_of_fst_eq_zero (p : N × N₁) (hp : p ∈ Γ) (h : p.1 = 0) : p = 0 := by
  refine Prod.ext h ((hr₁.injective hI.injective) ?_)
  rw [← (hΓ p).1 hp, h, map_zero, Prod.snd_zero, map_zero]

/-- From some power on every multiple is the first member of an agreeing pair, and the second
members contain a power. -/
theorem exists_forall_map_powerStage :
    ∃ e₀, ∀ e, e₀ ≤ e → (powerStage I Γ e).map (LinearMap.fst S N N₁) = I ^ e • ⊤ ∧
      I ^ (e + e₀) • (⊤ : Submodule S N₁) ≤ (powerStage I Γ e).map (LinearMap.snd S N N₁) := by
  obtain ⟨e₁, he₁⟩ := hr₁.exists_bound hI hr
  obtain ⟨e₂, he₂⟩ := hr.exists_bound hI hr₁
  refine ⟨max e₁ e₂, fun e he => ⟨le_antisymm ?_ fun v hv => ?_, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.2
  · obtain ⟨w, hw⟩ := he₁ v (Submodule.smul_mono_left
      (Ideal.pow_le_pow_right ((le_max_left _ _).trans he)) hv)
    exact ⟨(v, w), ⟨(hΓ _).2 hw.symm, hv⟩, rfl⟩
  · rw [Submodule.smul_le]
    intro t ht z _
    rw [pow_add] at ht
    refine Submodule.mul_induction_on ht (fun a ha b hb => ?_) fun a b ha hb => ?_
    · obtain ⟨v, hv⟩ := he₂ (b • z) (Submodule.smul_mem_smul
        (Ideal.pow_le_pow_right (le_max_right e₁ e₂) hb) trivial)
      refine ⟨(a • v, (a * b) • z), ⟨(hΓ _).2 ?_, Submodule.smul_mem_smul ha trivial⟩, rfl⟩
      show r (a • v) = r₁ ((a * b) • z)
      rw [mul_smul, r.map_smulₛₗ, r₁.map_smulₛₗ, hv]
    · rw [add_smul]
      exact add_mem ha hb

variable [Module R N] [IsScalarTower R S N] [Module R N₁] [IsScalarTower R S N₁] {a : ℕ}
  (hmon : IsMonogenicOfDegree R I a)
include hmon

/-- **The agreeing pairs over large powers of the ideal are stages.** -/
theorem exists_forall_isStage_powerStage :
    ∃ e₀, ∀ e, e₀ ≤ e → IsStage R I Γ (powerStage I Γ e) (n * (e * a)) ∧
      (powerStage I Γ e).map (LinearMap.fst S N N₁) = I ^ e • ⊤ := by
  classical
  obtain ⟨e₀, he₀⟩ := exists_forall_map_powerStage hΓ hr hr₁ hI
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨hfst, hsnd⟩ := he₀ e he
  set P := powerStage I Γ e
  set L := P.map (LinearMap.fst S N N₁) with hLdef
  set L₁ := P.map (LinearMap.snd S N N₁)
  obtain ⟨_, _⟩ := hr.isVolumeForm.finite_projective
  obtain ⟨_, _⟩ := hr₁.isVolumeForm.finite_projective
  -- the lattice of multiples is a summand of copies of the power
  have hL : Module.Projective S L ∧ Module.Finite S L := by
    rw [hfst]
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' S N
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hp
    have := hI.projective_pow e
    have : Module.Finite S ↥(I ^ e) := Module.Finite.iff_fg.2 hI.fg.pow
    have hmem : ∀ (v : (I ^ e • ⊤ : Submodule S N)) (j : Fin m), σ v.1 j ∈ I ^ e := by
      intro v j
      refine Submodule.smul_induction_on (p := fun y => σ y j ∈ I ^ e) v.2
        (fun t ht z _ => ?_) fun y z hy hz => ?_
      · rw [map_smul, Pi.smul_apply, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ ht
      · rw [map_add, Pi.add_apply]
        exact add_mem hy hz
    have hmem' : ∀ w : Fin m → ↥(I ^ e), p (fun j => (w j : S)) ∈ I ^ e • (⊤ : Submodule S N) :=
      fun w => by
      rw [pi_eq_sum_univ fun j => (w j : S), map_sum]
      exact sum_mem fun j _ => by
        rw [map_smul]
        exact Submodule.smul_mem_smul (w j).2 trivial
    let i' : (I ^ e • ⊤ : Submodule S N) →ₗ[S] (Fin m → ↥(I ^ e)) :=
      LinearMap.pi fun j => ((LinearMap.proj j ∘ₗ σ) ∘ₗ Submodule.subtype _).codRestrict _
        fun v => hmem v j
    let p' : (Fin m → ↥(I ^ e)) →ₗ[S] (I ^ e • ⊤ : Submodule S N) :=
      (p ∘ₗ (Submodule.subtype (I ^ e)).compLeft (Fin m)).codRestrict _ hmem'
    have hpi : p' ∘ₗ i' = LinearMap.id :=
      LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hσ v.1)
    have : Module.Projective S (Fin m → ↥(I ^ e)) :=
      .of_equiv (DirectSum.linearEquivFunOnFintype S (Fin m) fun _ => ↥(I ^ e))
    exact ⟨Module.Projective.of_split i' p' hpi,
      Module.Finite.of_surjective p' fun v => ⟨i' v, LinearMap.congr_fun hpi v⟩⟩
  -- the two images are one module
  have hPL : ∀ {N' : Type u} [AddCommGroup N'] [Module S N'] (f : N × N₁ →ₗ[S] N'),
      (∀ p ∈ P, f p = 0 → p = 0) → Nonempty (P ≃ₗ[S] P.map f) := fun f hf =>
    ⟨LinearEquiv.ofBijective ((f ∘ₗ P.subtype).codRestrict (P.map f)
      fun x => Submodule.mem_map_of_mem x.2)
      ⟨(injective_iff_map_eq_zero _).2 fun x hx =>
        Subtype.ext (hf x x.2 (congrArg Subtype.val hx)), by
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩⟩⟩
  obtain ⟨ε⟩ := hPL (LinearMap.fst S N N₁) fun p hp =>
    eq_zero_of_fst_eq_zero hΓ hr₁ hI p hp.1
  obtain ⟨ε₁⟩ := hPL (LinearMap.snd S N N₁) fun p hp =>
    eq_zero_of_snd_eq_zero hΓ hr hI p hp.1
  obtain ⟨_, _⟩ := hL
  have : Module.Projective S L₁ := .of_equiv (ε.symm ≪≫ₗ ε₁)
  have : Module.Finite S L₁ := .equiv (ε.symm ≪≫ₗ ε₁)
  have hle : I ^ (e + e₀) • (⊤ : Submodule S N) ≤ L :=
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_right e e₀))).trans hfst.ge
  obtain ⟨_, _⟩ := hI.quotient_of_projective (L := L) fun t ht v =>
    hle (Submodule.smul_mem_smul ht trivial)
  obtain ⟨_, _⟩ := hI.quotient_of_projective (L := L₁) fun t ht v =>
    hsnd (Submodule.smul_mem_smul ht trivial)
  -- of one volume
  have hvol : volumeIdeal ω₁ L₁ = volumeIdeal ω L := by
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨w, hw, rfl⟩
      choose p hp hpw using hw
      refine Ideal.subset_span ⟨fun i => (p i).1, fun i => ⟨p i, hp i, rfl⟩, hI.injective ?_⟩
      rw [← hr.volume_eq, ← hr₁.volume_eq]
      exact congrArg ωK (funext fun i =>
        ((hΓ _).1 (hp i).1).trans (congrArg r₁ (hpw i)))
    · rintro _ ⟨w, hw, rfl⟩
      choose p hp hpw using hw
      refine Ideal.subset_span ⟨fun i => (p i).2, fun i => ⟨p i, hp i, rfl⟩, hI.injective ?_⟩
      rw [← hr.volume_eq, ← hr₁.volume_eq]
      exact congrArg ωK (funext fun i =>
        (((congrArg r (hpw i)).symm).trans ((hΓ _).1 (hp i).1)).symm)
  -- and compare with copies of the functions
  let ω₀ : (Fin n → S) [⋀^Fin n]→ₗ[S] S := (Pi.basisFun S (Fin n)).det
  have hω₀ : IsVolumeForm ω₀ := by
    refine ⟨(Ideal.eq_top_iff_one _).2 ?_, fun v w => ?_⟩
    · rw [← (Pi.basisFun S (Fin n)).det_self]
      exact apply_mem_volumeIdeal _ fun _ => trivial
    · refine (Submodule.mem_span_range_iff_exists_fun S).2
        ⟨fun l => ω₀ (Function.update v l w), funext fun j => ?_⟩
      simp only [ω₀, Pi.basisFun_det_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h := congrFun (Matrix.mulVec_cramer (Matrix.of v).transpose w) j
      simp only [Matrix.mulVec, dotProduct, Matrix.cramer_transpose_apply, Matrix.transpose_apply,
        Matrix.det_transpose, Pi.smul_apply, smul_eq_mul, Matrix.of_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      refine congrArg (_ * ·) (congrArg Matrix.det ?_)
      ext b c
      rcases eq_or_ne b l with rfl | hb <;> simp [*, Matrix.updateRow_apply]
  let Φ : (Fin n → S) →ₗ[S] Fin n → S ⧸ I ^ e := (Submodule.mkQ (I ^ e)).compLeft (Fin n)
  have hΦ : Function.Surjective Φ := (Submodule.mkQ_surjective _).comp_left
  have hker : LinearMap.ker Φ = I ^ e • ⊤ := by
    refine le_antisymm (fun w hw => ?_) (Submodule.smul_le.2 fun t ht w _ => ?_)
    · rw [pi_eq_sum_univ w]
      exact sum_mem fun j _ => Submodule.smul_mem_smul
        ((Submodule.Quotient.mk_eq_zero _).1 (congrFun hw j)) trivial
    · exact funext fun j => (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mul_mem_right _ _ ht)
  let ε₀ : ((Fin n → S) ⧸ I ^ e • (⊤ : Submodule S (Fin n → S))) ≃ₗ[R] (Fin n → S ⧸ I ^ e) :=
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (Φ.quotKerEquivOfSurjective hΦ)).restrictScalars R
  have := hmon.finite_quotient e
  have := hmon.projective_quotient e
  have : Module.Projective R (Fin n → S ⧸ I ^ e) :=
    .of_equiv (DirectSum.linearEquivFunOnFintype R (Fin n) fun _ => S ⧸ I ^ e)
  have : Module.Projective R ((Fin n → S) ⧸ I ^ e • (⊤ : Submodule S (Fin n → S))) :=
    .of_equiv ε₀.symm
  have : Module.Finite R ((Fin n → S) ⧸ I ^ e • (⊤ : Submodule S (Fin n → S))) :=
    .equiv ε₀.symm
  have hrank : ∀ p, rankAtStalk (R := R) (N ⧸ L) p = n * (e * a) := fun p => by
    rw [hmon.rankAtStalk_eq_of_volumeIdeal_eq hr.isVolumeForm.volumeIdeal_top
      hr.isVolumeForm.smul_mem_span hω₀.volumeIdeal_top hω₀.smul_mem_span (e := e) (L := L)
      (L' := I ^ e • ⊤) hfst.ge le_rfl
      (by rw [hfst, hr.isVolumeForm.volumeIdeal_smul_top, hω₀.volumeIdeal_smul_top]) p,
      rankAtStalk_eq_of_equiv ε₀, rankAtStalk_pi]
    simp [hmon.rankAtStalk_quotient, finsum_eq_sum_of_fintype]
  refine ⟨⟨inf_le_left, ⟨‹_›, ‹_›, hrank⟩, ⟨‹_›, ‹_›, fun p => ?_⟩, e + e₀, hle, hsnd⟩, hfst⟩
  rw [hmon.rankAtStalk_eq_of_volumeIdeal_eq hr₁.isVolumeForm.volumeIdeal_top
    hr₁.isVolumeForm.smul_mem_span hr.isVolumeForm.volumeIdeal_top hr.isVolumeForm.smul_mem_span
    (L := L₁) (L' := L) hsnd hle hvol p, hrank p]

omit hr hmon [Module R N] [IsScalarTower R S N] [Module R N₁] [IsScalarTower R S N₁] in
/-- **Below every stage lie the agreeing pairs over a power of the ideal.** -/
theorem exists_powerStage_le {P : Submodule S (N × N₁)} (hP : P ≤ Γ) {e₁ : ℕ}
    (hle : I ^ e₁ • (⊤ : Submodule S N) ≤ P.map (LinearMap.fst S N N₁)) {e : ℕ} (he : e₁ ≤ e) :
    powerStage I Γ e ≤ P := by
  rintro p ⟨hp, hp'⟩
  obtain ⟨q, hq, hqp⟩ := hle (Submodule.smul_mono_left (Ideal.pow_le_pow_right he) hp')
  have := eq_zero_of_fst_eq_zero hΓ hr₁ hI (p - q) (Γ.sub_mem hp (hP hq))
    (by rw [Prod.fst_sub]; exact sub_eq_zero.2 hqp.symm)
  rwa [sub_eq_zero.1 this]

/-- Stages are directed downwards. -/
theorem exists_stage_le (s t : Stage R I Γ) :
    ∃ u : Stage R I Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1 := by
  obtain ⟨e₀, he₀⟩ := exists_forall_isStage_powerStage hΓ hr hr₁ hI hmon
  obtain ⟨es, hes, -⟩ := s.2.2.2.2
  obtain ⟨et, het, -⟩ := t.2.2.2.2
  exact ⟨⟨(_, _), (he₀ (e₀ + es + et) (by omega)).1⟩,
    exists_powerStage_le hΓ hr₁ hI s.2.1 hes (by omega),
    exists_powerStage_le hΓ hr₁ hI t.2.1 het (by omega)⟩

end LanglandsSpectral

end
