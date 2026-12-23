import Canon.Lemmas.HandleCalculus.Gompf.KernelForm.Rotation
import Mathlib.Topology.LocalAtTarget

/-!
# Twisted cohomology at an end

Let `f` be a map from a compact space, `W` a subset of the target with a twist and `K` a compact
set, such as the complement of `W`. The germs at `K` are the cochains of `W` modulo those that vanish
near each point of `K`, and likewise for the preimages. If at each point of `K` either `f` is
one-to-one over a neighbourhood, or the point and its preimages have small acyclic neighbourhoods,
then `f` induces an isomorphism of the cohomology of the germs.

## Main results

* `HandleCalculus.Gompf.GermComplex.isAcyclic_of_forall_singleton`: acyclicity is local.
* `HandleCalculus.Gompf.isAcyclic_coneGerms`: the cone of the map of germs is acyclic.
* `HandleCalculus.Gompf.exists_pullback_sub_isGermNull`: surjectivity.
* `HandleCalculus.Gompf.isGermNull_of_pullback`: injectivity.
-/

noncomputable section

open Canon Finsupp Set Topology

namespace HandleCalculus.Gompf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R]

/-- A differential module with the submodules of the elements that vanish near each point of a
set. -/
structure GermComplex (R Y M : Type) [CommRing R] [TopologicalSpace Y] [AddCommGroup M]
    [Module R M] where
  /-- The differential. -/
  d : M →ₗ[R] M
  /-- The elements that vanish near each point of a set. -/
  zero : Set Y → Submodule R M
  d_d : ∀ c, d (d c) = 0
  d_mem : ∀ ⦃K c⦄, c ∈ zero K → d c ∈ zero K
  zero_empty : zero ∅ = ⊤
  zero_union : ∀ K L, zero (K ∪ L) = zero K ⊓ zero L
  exists_isOpen : ∀ ⦃K c⦄, IsCompact K → c ∈ zero K → ∃ U, IsOpen U ∧ K ⊆ U ∧ c ∈ zero U
  exists_add : ∀ ⦃K L c⦄, IsCompact K → IsCompact L → c ∈ zero (K ∩ L) →
    ∃ a ∈ zero K, ∃ b ∈ zero L, a + b = c

namespace GermComplex

variable {M : Type} [AddCommGroup M] [Module R M] (G : GermComplex R Y M) {K L : Set Y}

/-- The germs at a set have no cohomology. -/
def IsAcyclic (K : Set Y) : Prop := ∀ c, G.d c ∈ G.zero K → ∃ e, c - G.d e ∈ G.zero K

theorem zero_anti (h : K ⊆ L) : G.zero L ≤ G.zero K := by
  rw [← union_eq_right.2 h, G.zero_union]
  exact inf_le_left

/-- **Acyclicity is local**, for germs at a compact set that embeds into a Euclidean space near each
of its points. -/
theorem isAcyclic_of_forall_singleton [T2Space Y] (hK : IsCompact K)
    (hpt : ∀ y ∈ K, G.IsAcyclic {y})
    (hloc : ∀ y ∈ K, ∃ U ∈ 𝓝 y, ∃ (n : ℕ) (g : Y → Fin n → ℝ), ContinuousOn g U ∧ InjOn g U) :
    G.IsAcyclic K := by
  let T : VanishingTheory.{0, 0} Y :=
    { Cls := M
      IsCycle := fun K c ↦ G.d c ∈ G.zero K
      IsNull := fun K c ↦ ∃ e, c - G.d e ∈ G.zero K
      Lower := G.IsAcyclic
      isCycle_mono := fun _ _ _ h hc ↦ G.zero_anti h hc
      isNull_mono := fun _ _ _ h ⟨e, he⟩ ↦ ⟨e, G.zero_anti h he⟩
      isNull_empty := fun _ ↦ ⟨0, G.zero_empty.symm ▸ trivial⟩
      isNull_nhds := fun K c hK ⟨e, he⟩ ↦ by
        obtain ⟨U, hU, hKU, h⟩ := G.exists_isOpen hK he
        exact ⟨U, hU, hKU, fun L _ hL _ ↦ ⟨e, G.zero_anti hL h⟩⟩
      isNull_union := fun K L c hK hL _ ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hlow ↦ by
        have hsub : G.d (e₁ - e₂) = (c - G.d e₂) - (c - G.d e₁) := by rw [map_sub]; abel
        obtain ⟨b, hb⟩ := hlow (e₁ - e₂) (hsub ▸ sub_mem (H := G.zero (K ∩ L))
          (G.zero_anti inter_subset_right h₂) (G.zero_anti inter_subset_left h₁))
        obtain ⟨p, hp, q, hq, hpq⟩ := G.exists_add hK hL hb
        have hq' : e₁ - G.d b - p = e₂ + q := by
          rw [sub_eq_iff_eq_add, add_assoc, add_comm q, hpq]
          abel
        refine ⟨e₁ - G.d b - p, G.zero_union K L ▸ Submodule.mem_inf.2 ⟨?_, ?_⟩⟩
        · have : c - G.d (e₁ - G.d b - p) = (c - G.d e₁) + G.d p := by
            rw [map_sub, map_sub, G.d_d]
            abel
          exact this ▸ add_mem h₁ (G.d_mem hp)
        · have : c - G.d (e₁ - G.d b - p) = (c - G.d e₂) - G.d q := by
            rw [hq', map_add]
            abel
          exact this ▸ sub_mem h₂ (G.d_mem hq) }
  exact T.isAcyclicOn_of_forall_singleton (fun _ _ h ↦ h) hK hpt hloc

end GermComplex

section Cochains

variable {W : Set Y} (θ : EdgeTwist W R)

/-- The germs of the cochains of a subspace, in all degrees at once. -/
def cochainGerms [T2Space Y] : GermComplex R Y (AnySimplex W → R) where
  d := θ.totalCoboundary
  zero := totalZero R W
  d_d := θ.totalCoboundary_totalCoboundary
  d_mem _ _ h := θ.totalCoboundary_mem_totalZero h
  zero_empty := totalZero_empty
  zero_union _ _ := totalZero_union
  exists_isOpen _ _ _ h := exists_isOpen_mem_totalZero h
  exists_add _ _ _ hK hL h := by
    obtain ⟨a, b, ha, hb, hab, -⟩ := exists_add_of_mem_totalZero_inter hK hL h
    exact ⟨a, ha, b, hb, hab⟩

variable {θ}

/-- The germs at a point with small acyclic neighbourhoods are acyclic. -/
theorem HasAcyclicNhds.isAcyclic [T2Space Y] {y : Y} (h : HasAcyclicNhds θ y) :
    (cochainGerms θ).IsAcyclic {y} := by
  intro Φ hΦ
  obtain ⟨U, hU, hU'⟩ := hΦ y rfl
  obtain ⟨V, hV, hVU, hVa⟩ := h U hU
  have hd (k : ℕ) (σ : SingularSimplex W (k + 1)) (hσ : range σ ⊆ Subtype.val ⁻¹' V) :
      θ.coboundary k (fun τ ↦ Φ ⟨k, τ⟩) σ = 0 :=
    (θ.totalCoboundary_succ Φ σ).symm.trans (hU' ⟨k + 1, σ⟩ (hσ.trans (preimage_mono hVU)))
  have hz (k : ℕ) : (fun τ ↦ Φ ⟨k, τ⟩) ∈ zeroWithin R (∅ : Set W) k := by
    rw [zeroWithin_empty]
    trivial
  choose Ψ _ hΨ using fun k ↦ hVa.exists_sub_coboundary_eq_zero (hz (k + 1)) (hd (k + 1))
  refine ⟨fun p ↦ Ψ p.1 p.2, ?_⟩
  rintro _ rfl
  refine ⟨V, hV, fun ⟨k, σ⟩ hσ ↦ ?_⟩
  cases k with
  | zero =>
    show Φ ⟨0, σ⟩ - θ.totalCoboundary _ ⟨0, σ⟩ = 0
    rw [θ.totalCoboundary_zero, sub_zero]
    exact hVa.eq_zero (hz 0) (hd 0) hσ
  | succ k =>
    show Φ ⟨k + 1, σ⟩ - θ.totalCoboundary _ ⟨k + 1, σ⟩ = 0
    rw [θ.totalCoboundary_succ]
    exact hΨ k σ hσ

/-- A cochain of one degree is null among the germs if it is so among the cochains of all
degrees. -/
theorem isGermNull_of_sub_mem {K : Set Y} {Φ Ψ : AnySimplex W → R} {k : ℕ}
    (h : Φ - θ.totalCoboundary Ψ ∈ totalZero R W K) :
    IsGermNull ⟨Subtype.val, continuous_subtype_val⟩ θ (zeroWithin R ∅) K k
      fun σ ↦ Φ ⟨k, σ⟩ := by
  have h := EdgeTwist.component_mem_locallyZero (k := k) h
  cases k with
  | zero =>
    refine (congrArg (· ∈ locallyZero R _ K 0) (funext fun σ ↦ ?_)).mp h
    rw [Pi.sub_apply, θ.totalCoboundary_zero, sub_zero]
  | succ k =>
    refine ⟨fun τ ↦ Ψ ⟨k, τ⟩, zeroWithin_empty (R := R) (Y := W) ▸ trivial, ?_⟩
    refine (congrArg (· ∈ locallyZero R _ K (k + 1)) (funext fun σ ↦ ?_)).mp h
    rw [Pi.sub_apply, Pi.sub_apply, θ.totalCoboundary_succ]

/-- The converse of `isGermNull_of_sub_mem`. -/
theorem exists_sub_mem_of_isGermNull {K : Set Y} {k : ℕ} {φ : SingularSimplex W k → R}
    (h : IsGermNull ⟨Subtype.val, continuous_subtype_val⟩ θ (zeroWithin R ∅) K k φ) :
    ∃ Ψ, extendDegree k φ - θ.totalCoboundary Ψ ∈ totalZero R W K := by
  cases k with
  | zero => exact ⟨0, by simpa using EdgeTwist.extendDegree_mem_totalZero h⟩
  | succ k =>
    obtain ⟨ψ, -, h⟩ := h
    exact ⟨extendDegree k ψ, by
      simpa [EdgeTwist.totalCoboundary_extendDegree] using EdgeTwist.extendDegree_mem_totalZero h⟩

end Cochains

section Map

variable {W K : Set Y} (θ : EdgeTwist W R) (f : C(X, Y)) {y : Y}

/-- A simplex of the preimage of `W`, mapped to `W`. -/
def push (p : AnySimplex (f ⁻¹' W)) : AnySimplex W :=
  ⟨p.1, (f.restrictPreimage W).comp p.2⟩

/-- The cochains of all degrees pulled back along a map. -/
def pull : (AnySimplex W → R) →ₗ[R] (AnySimplex (f ⁻¹' W) → R) :=
  LinearMap.funLeft R R (push f)

theorem totalCoboundary_pull (Φ : AnySimplex W → R) :
    (θ.comap (f.restrictPreimage W)).totalCoboundary (pull f Φ) = pull f (θ.totalCoboundary Φ) := by
  funext ⟨k, σ⟩
  cases k with
  | zero => exact (EdgeTwist.totalCoboundary_zero _ _ _).trans (θ.totalCoboundary_zero _ _).symm
  | succ k =>
    refine (EdgeTwist.totalCoboundary_succ _ _ _).trans
      (Eq.trans ?_ (θ.totalCoboundary_succ _ _).symm)
    exact congrFun (θ.coboundary_comap (f.restrictPreimage W) fun τ ↦ Φ ⟨k, τ⟩) σ

variable {f}

theorem push_subset_iff {p : AnySimplex (f ⁻¹' W)} {U : Set Y} :
    range (push f p).2 ⊆ Subtype.val ⁻¹' U ↔ range p.2 ⊆ Subtype.val ⁻¹' (f ⁻¹' U) := by
  simp only [range_subset_iff]
  rfl

theorem pull_mem_totalZero {Φ : AnySimplex W → R} (hΦ : Φ ∈ totalZero R W K) :
    pull f Φ ∈ totalZero R (f ⁻¹' W) (f ⁻¹' K) := fun x hx ↦ by
  obtain ⟨U, hU, hU'⟩ := hΦ (f x) hx
  exact ⟨f ⁻¹' U, f.continuous.continuousAt hU, fun p hp ↦ hU' _ (push_subset_iff.2 hp)⟩

variable (f)

/-- The differential of the cone of the pullback of cochains along a map. -/
def coneDifferential : (AnySimplex W → R) × (AnySimplex (f ⁻¹' W) → R) →ₗ[R]
    (AnySimplex W → R) × (AnySimplex (f ⁻¹' W) → R) :=
  (θ.totalCoboundary ∘ₗ .fst R _ _).prod
    (pull f ∘ₗ .fst R _ _ - (θ.comap (f.restrictPreimage W)).totalCoboundary ∘ₗ .snd R _ _)

variable [T2Space X] [T2Space Y] [CompactSpace X]

/-- The germs of the cone of the pullback of cochains along a map. -/
def coneGerms : GermComplex R Y ((AnySimplex W → R) × (AnySimplex (f ⁻¹' W) → R)) where
  d := coneDifferential θ f
  zero K := (totalZero R W K).prod (totalZero R (f ⁻¹' W) (f ⁻¹' K))
  d_d c := Prod.ext (θ.totalCoboundary_totalCoboundary _) (by
    simp [coneDifferential, totalCoboundary_pull, EdgeTwist.totalCoboundary_totalCoboundary])
  d_mem _ _ h := Submodule.mem_prod.2 ⟨θ.totalCoboundary_mem_totalZero h.1,
    sub_mem (pull_mem_totalZero h.1) (EdgeTwist.totalCoboundary_mem_totalZero _ h.2)⟩
  zero_empty := by simp [totalZero_empty]
  zero_union K L := by
    rw [preimage_union, totalZero_union, totalZero_union]
    exact (Submodule.prod_inf_prod _ _ _ _).symm
  exists_isOpen K c hK h := by
    obtain ⟨U, hU, hKU, h₁⟩ := exists_isOpen_mem_totalZero h.1
    obtain ⟨V, hV, hKV, h₂⟩ := exists_isOpen_mem_totalZero h.2
    refine ⟨U ∩ (f '' Vᶜ)ᶜ, hU.inter (f.continuous.isClosedMap _ hV.isClosed_compl).isOpen_compl,
      subset_inter hKU fun y hy ⟨x, hx, hxy⟩ ↦ hx (hKV (show f x ∈ K from hxy ▸ hy)),
      totalZero_anti inter_subset_left h₁, totalZero_anti (fun x hx ↦ ?_) h₂⟩
    exact not_not.1 fun h ↦ hx.2 ⟨x, h, rfl⟩
  exists_add K L c hK hL h := by
    obtain ⟨a, b, ha, hb, hab, -⟩ := exists_add_of_mem_totalZero_inter hK hL h.1
    obtain ⟨a', b', ha', hb', hab', -⟩ := exists_add_of_mem_totalZero_inter
      (hK.isClosed.preimage f.continuous).isCompact
      (hL.isClosed.preimage f.continuous).isCompact h.2
    exact ⟨(a, a'), ⟨ha, ha'⟩, (b, b'), ⟨hb, hb'⟩, Prod.ext hab hab'⟩

variable {θ f}

omit [T2Space X] in
/-- Over an open set over which the map is one-to-one, every simplex lifts. -/
theorem exists_push_eq {O : Set Y} (hO : ∀ q ∈ O, ∃! p, f p = q) {p : AnySimplex W}
    (hp : range p.2 ⊆ Subtype.val ⁻¹' O) : ∃ p' : AnySimplex (f ⁻¹' W), push f p' = p := by
  have hbij : Function.Bijective (O.restrictPreimage f) :=
    ⟨fun a b h ↦ Subtype.ext ((hO _ a.2).unique rfl (congrArg Subtype.val h).symm), fun q ↦ by
      obtain ⟨x, hx, -⟩ := hO q q.2
      exact ⟨⟨x, show f x ∈ O from hx ▸ q.2⟩, Subtype.ext hx⟩⟩
  let e := (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed f.continuous.restrictPreimage
    (IsClosedMap.restrictPreimage f.continuous.isClosedMap O)
  have he (q : O) : f (e.symm q) = q := congrArg Subtype.val (e.apply_symm_apply q)
  obtain ⟨k, σ⟩ := p
  let τ : SingularSimplex (f ⁻¹' W) k :=
    ⟨fun t ↦ ⟨e.symm ⟨σ t, hp ⟨t, rfl⟩⟩, show f _ ∈ W from he _ ▸ (σ t).2⟩, by fun_prop⟩
  exact ⟨⟨k, τ⟩, congrArg (Sigma.mk k) (ContinuousMap.ext fun t ↦ Subtype.ext (he _))⟩

omit [T2Space X] [T2Space Y] [CompactSpace X] in
/-- Over an open set over which the map is one-to-one, the lift of a simplex is unique. -/
theorem eq_of_push_eq {O : Set Y} (hO : ∀ q ∈ O, ∃! p, f p = q) {p p' : AnySimplex (f ⁻¹' W)}
    (hp : range (push f p).2 ⊆ Subtype.val ⁻¹' O) (h : push f p' = push f p) : p' = p := by
  obtain ⟨k, σ⟩ := p
  obtain ⟨k', τ⟩ := p'
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  refine congrArg (Sigma.mk _) (ContinuousMap.ext fun t ↦ Subtype.ext ?_)
  exact (hO _ (hp ⟨t, rfl⟩)).unique
    (congrArg Subtype.val (DFunLike.congr_fun (eq_of_heq h) t)) rfl

/-- Where the map is one-to-one over a neighbourhood of a point, the germs of the cone vanish. -/
theorem isAcyclic_coneGerms_of_injective (hy : ∀ᶠ q in 𝓝 y, ∃! p, f p = q) :
    (coneGerms θ f).IsAcyclic {y} := by
  classical
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 hy
  obtain ⟨x, hx, hx'⟩ := hO y hyO
  have hfib : f ⁻¹' {y} = {x} := subset_antisymm (fun z hz ↦ hx' z hz) (singleton_subset_iff.2 hx)
  have hpull {Φ : AnySimplex W → R} (h : pull f Φ ∈ totalZero R (f ⁻¹' W) (f ⁻¹' {y})) :
      Φ ∈ totalZero R W {y} := by
    obtain ⟨V, hV, hV'⟩ := h x hx
    rw [← nhdsSet_singleton, ← hfib, ← f.continuous.isClosedMap.comap_nhds_eq f.continuous] at hV
    obtain ⟨U, hU, hUV⟩ := hV
    rintro _ rfl
    refine ⟨U ∩ O, Filter.inter_mem hU (hOo.mem_nhds hyO), fun p hp ↦ ?_⟩
    obtain ⟨p, rfl⟩ := exists_push_eq hO (hp.trans (preimage_mono inter_subset_right))
    exact hV' p ((push_subset_iff.1 (hp.trans (preimage_mono inter_subset_left))).trans
      (preimage_mono hUV))
  rintro ⟨Φ, Ψ⟩ ⟨-, h⟩
  let χ : AnySimplex W → R := Function.extend (push f) Ψ 0
  have hχ : Ψ - pull f χ ∈ totalZero R (f ⁻¹' W) (f ⁻¹' {y}) := fun z hz ↦
    ⟨f ⁻¹' O, f.continuous.continuousAt (hOo.mem_nhds (hz.symm ▸ hyO)), fun p hp ↦ by
      have hp' : ∃ p', push f p' = push f p := ⟨p, rfl⟩
      show Ψ p - Function.extend (push f) Ψ 0 (push f p) = 0
      rw [Function.extend_def, dif_pos hp',
        eq_of_push_eq hO (push_subset_iff.2 hp) (Classical.choose_spec hp'), sub_self]⟩
  refine ⟨(χ, 0), hpull ?_, ?_⟩
  · have e : pull f (Φ - θ.totalCoboundary χ) =
        pull f Φ - (θ.comap (f.restrictPreimage W)).totalCoboundary Ψ +
          (θ.comap (f.restrictPreimage W)).totalCoboundary (Ψ - pull f χ) := by
      rw [map_sub, map_sub, totalCoboundary_pull]
      abel
    exact e ▸ add_mem h (EdgeTwist.totalCoboundary_mem_totalZero _ hχ)
  · show Ψ - (pull f χ - (θ.comap (f.restrictPreimage W)).totalCoboundary 0) ∈
      totalZero R (f ⁻¹' W) (f ⁻¹' {y})
    rwa [map_zero, sub_zero]

/-- Where the germs of the source and of the target vanish, so do those of the cone. -/
theorem isAcyclic_coneGerms_of_isAcyclic (hy : (cochainGerms θ).IsAcyclic {y})
    (hx : (cochainGerms (θ.comap (f.restrictPreimage W))).IsAcyclic (f ⁻¹' {y})) :
    (coneGerms θ f).IsAcyclic {y} := by
  rintro ⟨Φ, Ψ⟩ ⟨h, h'⟩
  obtain ⟨χ, hχ⟩ := hy Φ h
  have e : (θ.comap (f.restrictPreimage W)).totalCoboundary (Ψ - pull f χ) =
      pull f (Φ - θ.totalCoboundary χ) -
        (pull f Φ - (θ.comap (f.restrictPreimage W)).totalCoboundary Ψ) := by
    rw [map_sub, map_sub, totalCoboundary_pull]
    abel
  obtain ⟨ω, hω⟩ := hx (Ψ - pull f χ) (e ▸ sub_mem (pull_mem_totalZero hχ) h')
  refine ⟨(χ, -ω), hχ, ?_⟩
  show Ψ - (pull f χ - (θ.comap (f.restrictPreimage W)).totalCoboundary (-ω)) ∈
    totalZero R (f ⁻¹' W) (f ⁻¹' {y})
  rwa [map_neg, sub_neg_eq_add, ← sub_sub]

/-- **The isomorphism at an end**, as acyclicity of the germs of the cone. -/
theorem isAcyclic_coneGerms (hK : IsCompact K)
    (hX : ∀ x, f x ∈ K → ∃ U ∈ 𝓝 x, ∃ (n : ℕ) (g : X → Fin n → ℝ), ContinuousOn g U ∧ InjOn g U)
    (hY : ∀ y ∈ K, ∃ U ∈ 𝓝 y, ∃ (n : ℕ) (g : Y → Fin n → ℝ), ContinuousOn g U ∧ InjOn g U)
    (h : ∀ y ∈ K, (∀ᶠ q in 𝓝 y, ∃! p, f p = q) ∨ HasAcyclicNhds θ y ∧
      ∀ x, f x = y → HasAcyclicNhds (θ.comap (f.restrictPreimage W)) x) :
    (coneGerms θ f).IsAcyclic K := by
  refine (coneGerms θ f).isAcyclic_of_forall_singleton hK (fun y hy ↦ ?_) hY
  obtain h | ⟨h, h'⟩ := h y hy
  · exact isAcyclic_coneGerms_of_injective h
  · refine isAcyclic_coneGerms_of_isAcyclic h.isAcyclic ?_
    refine (cochainGerms _).isAcyclic_of_forall_singleton
      (isClosed_singleton.preimage f.continuous).isCompact (fun x hx ↦ (h' x hx).isAcyclic)
      fun x hx ↦ hX x (hx.symm ▸ hy)

variable {k : ℕ} (h : (coneGerms θ f).IsAcyclic K)
include h

/-- Acyclicity of the germs of the cone, for its two components. -/
theorem exists_of_isAcyclic_coneGerms {Φ : AnySimplex W → R} {Ψ : AnySimplex (f ⁻¹' W) → R}
    (h₁ : θ.totalCoboundary Φ ∈ totalZero R W K)
    (h₂ : pull f Φ - (θ.comap (f.restrictPreimage W)).totalCoboundary Ψ ∈
      totalZero R (f ⁻¹' W) (f ⁻¹' K)) :
    ∃ χ ω, Φ - θ.totalCoboundary χ ∈ totalZero R W K ∧
      Ψ - pull f χ - (θ.comap (f.restrictPreimage W)).totalCoboundary ω ∈
        totalZero R (f ⁻¹' W) (f ⁻¹' K) := by
  obtain ⟨⟨χ, ω⟩, h, h'⟩ := h (Φ, Ψ) ⟨h₁, h₂⟩
  have e : Ψ - pull f χ - (θ.comap (f.restrictPreimage W)).totalCoboundary (-ω) =
      Ψ - (pull f χ - (θ.comap (f.restrictPreimage W)).totalCoboundary ω) := by
    rw [map_neg]
    abel
  exact ⟨χ, -ω, h, e ▸ h'⟩

/-- **Surjectivity at an end.** If the germs of the cone are acyclic, each cocycle of germs of the
preimage is cohomologous to the pullback of one. -/
theorem exists_pullback_sub_isGermNull {φ : SingularSimplex (f ⁻¹' W) k → R}
    (hφ : (θ.comap (f.restrictPreimage W)).coboundary k φ ∈
      locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ (f ⁻¹' K) (k + 1)) :
    ∃ φ' : SingularSimplex W k → R,
      θ.coboundary k φ' ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ K (k + 1) ∧
      IsGermNull ⟨Subtype.val, continuous_subtype_val⟩ (θ.comap (f.restrictPreimage W))
        (zeroWithin R ∅) (f ⁻¹' K) k (φ - fun σ ↦ φ' ((f.restrictPreimage W).comp σ)) := by
  obtain ⟨χ, ω, h₁, h₂⟩ := exists_of_isAcyclic_coneGerms h (Φ := 0) (Ψ := extendDegree k φ)
    (by rw [map_zero]; exact zero_mem _) (by
      rw [map_zero, zero_sub, EdgeTwist.totalCoboundary_extendDegree]
      exact neg_mem (EdgeTwist.extendDegree_mem_totalZero hφ))
  refine ⟨fun σ ↦ χ ⟨k, σ⟩, ?_, ?_⟩
  · rw [zero_sub] at h₁
    have h := EdgeTwist.component_mem_locallyZero (k := k + 1) (neg_mem h₁)
    simpa only [neg_neg, θ.totalCoboundary_succ] using h
  · have h := isGermNull_of_sub_mem (k := k) h₂
    simp only [Pi.sub_apply, extendDegree_apply] at h
    exact h

/-- **Injectivity at an end.** If the germs of the cone are acyclic, a cocycle of germs is null if
its pullback is. -/
theorem isGermNull_of_pullback {φ : SingularSimplex W k → R}
    (hφ : θ.coboundary k φ ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ K (k + 1))
    (hφ' : IsGermNull ⟨Subtype.val, continuous_subtype_val⟩ (θ.comap (f.restrictPreimage W))
      (zeroWithin R ∅) (f ⁻¹' K) k fun σ ↦ φ ((f.restrictPreimage W).comp σ)) :
    IsGermNull ⟨Subtype.val, continuous_subtype_val⟩ θ (zeroWithin R ∅) K k φ := by
  obtain ⟨ω, hω⟩ := exists_sub_mem_of_isGermNull hφ'
  have hpull : pull f (extendDegree k φ) =
      extendDegree k fun σ ↦ φ ((f.restrictPreimage W).comp σ) := by
    funext ⟨j, σ⟩
    obtain rfl | hj := eq_or_ne j k
    · exact (extendDegree_apply φ _).trans
        (extendDegree_apply (fun σ ↦ φ ((f.restrictPreimage W).comp σ)) σ).symm
    · exact (extendDegree_apply_of_ne φ hj).trans (extendDegree_apply_of_ne _ hj).symm
  obtain ⟨χ, -, h₁, -⟩ := exists_of_isAcyclic_coneGerms h (Φ := extendDegree k φ) (Ψ := ω)
    (by
      rw [EdgeTwist.totalCoboundary_extendDegree]
      exact EdgeTwist.extendDegree_mem_totalZero hφ) (hpull ▸ hω)
  simpa only [extendDegree_apply] using isGermNull_of_sub_mem (k := k) h₁

omit h in
/-- Surjectivity at an end, for the complement of an open set each point of which is good. -/
theorem exists_pullback_sub_coboundary_mem [CompactSpace Y] (hW : IsOpen W)
    (hX : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ (n : ℕ) (g : X → Fin n → ℝ), ContinuousOn g U ∧ InjOn g U)
    (hY : ∀ y : Y, ∃ U ∈ 𝓝 y, ∃ (n : ℕ) (g : Y → Fin n → ℝ), ContinuousOn g U ∧ InjOn g U)
    (h : ∀ y ∉ W, (∀ᶠ q in 𝓝 y, ∃! p, f p = q) ∨ HasAcyclicNhds θ y ∧
      ∀ x, f x = y → HasAcyclicNhds (θ.comap (f.restrictPreimage W)) x)
    {ψ : SingularSimplex (f ⁻¹' W) (k + 1) → R}
    (hψ : (θ.comap (f.restrictPreimage W)).coboundary (k + 1) ψ ∈
      locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ (f ⁻¹' W)ᶜ (k + 2)) :
    ∃ (ψ' : SingularSimplex W (k + 1) → R) (η : SingularSimplex (f ⁻¹' W) k → R),
      θ.coboundary (k + 1) ψ' ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ (k + 2) ∧
      (ψ - fun σ ↦ ψ' ((f.restrictPreimage W).comp σ)) -
          (θ.comap (f.restrictPreimage W)).coboundary k η ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ (f ⁻¹' W)ᶜ (k + 1) := by
  obtain ⟨ψ', h', η, -, h⟩ := exists_pullback_sub_isGermNull
    (isAcyclic_coneGerms hW.isClosed_compl.isCompact (fun x _ ↦ hX x) (fun y _ ↦ hY y) h) hψ
  exact ⟨ψ', η, h', h⟩

end Map

end HandleCalculus.Gompf
